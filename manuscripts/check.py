"""Check the manuscript catalogue. Optionally rebuild one manuscript or all of them."""

import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path
from urllib.parse import unquote, urlsplit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SUMS = HERE / "SHA256SUMS"
INDEX = HERE / "README.md"
RESEARCH = ROOT / "research"
INPUT = re.compile(r"\\(?:input|include|includegraphics)(?:\[[^\]]*\])?\{([^}]+)\}")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sources(folder):
    """Follow the literal input paths used by these manuscripts."""
    seen = set()
    pending = [folder / "main.tex"]
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        require(
            path.is_file() and path.resolve() == path and path.is_relative_to(folder),
            f"Missing or nonlocal input {path}",
        )
        seen.add(path)
        if path.suffix == ".tex":
            for name in INPUT.findall(path.read_text(encoding="utf-8")):
                item = folder / name
                pending.append(item if item.suffix else item.with_suffix(".tex"))
    return seen


def summary(report):
    """Compute the columns of the verification table from the Lean record."""
    topics = {Path(p).stem for p in report["sources"] if p.startswith("research/")}
    all_modules = set(report["inventory"])

    def counts(group):
        items = [report["inventory"][m] for m in group]
        return (
            len(items),
            sum(a["declarations"] for a in items),
            sum(a["theorems"] for a in items),
            sum(m in group for m in report["locations"].values()),
        )

    guide = (RESEARCH / "verification.md").read_text(encoding="utf-8").splitlines()
    columns = [counts(g) for g in (all_modules - topics, topics, all_modules)]
    labels = ("Modules", "Declarations", "Theorems", "Selected names")
    for label, values in zip(labels, zip(*columns), strict=True):
        row = " | ".join([label, *(f"{x:,}" for x in values)])
        require(f"| {row} |" in guide, f"Update the verification guide row for {label}")


def catalogue():
    report = json.loads((RESEARCH / "checks/verification.json").read_bytes())
    modules = report["locations"]
    require(report["status"] == "PASS", "The Lean record is incomplete")
    summary(report)
    editions = {}
    titles = set()
    text = INDEX.read_text(encoding="utf-8")
    for section in re.split(r"^### ", text, flags=re.MULTILINE)[1:]:
        heading, _, body = section.partition("\n")
        body = re.split(r"^## ", body, maxsplit=1, flags=re.MULTILINE)[0]
        match = re.fullmatch(r"\[([^]]+)\]\(([a-z0-9-]+/[a-z0-9-]+)\.pdf\)", heading)
        require(match, f"Missing PDF link in {heading}")
        title, key = match.groups()
        require(title not in titles and key not in editions, f"Duplicate paper {title}")
        require(
            re.findall(r"\[TeX\]\(([^)]+)\)", body) == [f"{key}/main.tex"],
            f"Mismatched source for {title}",
        )
        require(
            re.search(r"\[Details\]\(\.\./research/[^)]+\.md\)", body),
            f"Missing topic link for {title}",
        )
        formal = re.search(r"\[`([^`]+)`\]\(\.\./(research/lean/[^)]+\.lean)\)", body)
        require(formal, f"Missing Lean link for {title}")
        name, target = formal.groups()
        names = [s for s in modules if s == name or s.endswith("." + name)]
        require(
            len(names) == 1
            and modules[names[0]] == Path(target).stem
            and target in report["sources"],
            f"Check Lean entry {name} for {title}",
        )
        titles.add(title)
        editions[key] = sources(HERE / key) | {HERE / (key + ".pdf")}
    require(editions, "No catalogue rows")
    return editions


def local_links():
    docs = [
        ROOT / "README.md",
        ROOT / "generator/README.md",
        INDEX,
        *RESEARCH.rglob("*.md"),
    ]
    count = 0
    for doc in docs:
        text = doc.read_text(encoding="utf-8")
        lines = text.splitlines()
        require(
            "$" not in lines and lines.count("$$") % 2 == 0,
            f"Check display math in {doc}",
        )
        # In GFM, a detached row renders as literal prose.
        for i, line in enumerate(lines):
            if not (line.startswith("| ") and line.endswith(" |")):
                continue
            if i and lines[i - 1].startswith("| "):
                continue
            require(
                i + 1 < len(lines)
                and re.fullmatch(r"\|(?: *:?-+:? *\|)+", lines[i + 1]),
                f"Missing table header or separator in {doc} at line {i + 1}",
            )
        for link in re.findall(r"\]\(([^)]+)\)", text):
            url = urlsplit(link)
            if url.scheme in {"https", "http"}:
                continue
            file = (doc.parent / unquote(url.path)).resolve() if url.path else doc
            require(
                not url.scheme and file.is_relative_to(ROOT) and file.exists(),
                f"{doc.name} has a broken link to {link}",
            )
            if url.fragment and file.suffix == ".md":
                headings = re.findall(
                    r"^#+ (.+)$", file.read_text(encoding="utf-8"), re.MULTILINE
                )
                ids = {
                    re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
                    for h in headings
                }
                require(
                    unquote(url.fragment) in ids,
                    f"{doc.name} has a broken anchor in {link}",
                )
            count += 1
    return count


def rebuild(key, offline):
    with tempfile.TemporaryDirectory() as tmp:
        cmd = ["tectonic", "--untrusted", "--keep-logs", "--outdir", tmp]
        if offline:
            cmd.append("--only-cached")
        subprocess.run(
            cmd + ["main.tex"],
            check=True,
            cwd=HERE / key,
            env={**os.environ, "SOURCE_DATE_EPOCH": "1797552000", "TZ": "UTC"},
        )
        log = (Path(tmp) / "main.log").read_text(encoding="utf-8")
        issues = re.findall(
            r"^.*(?:Overfull \\[hv]box|Missing character|LaTeX Warning:|undefined references).*$",
            log,
            re.MULTILINE | re.IGNORECASE,
        )
        require(not issues, key + "\n" + "\n".join(issues))
        return (Path(tmp) / "main.pdf").read_bytes()


def page_text(pdf):
    return subprocess.check_output(["pdftotext", "-layout", "-", "-"], input=pdf)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--rebuild", metavar="PATH", help="compare page text, or use all")
    mode.add_argument(
        "--update", metavar="PATH", help="replace the named PDF and its hashes"
    )
    parser.add_argument(
        "--offline", action="store_true", help="use cached TeX packages only"
    )
    args = parser.parse_args()
    entries = catalogue()
    paper = args.update or args.rebuild
    if paper and paper not in entries and args.rebuild != "all":
        parser.error("Choose " + ", ".join(entries))
    files = set().union(*entries.values())
    actual = {p for p in HERE.glob("*/*") if p.suffix == ".pdf"}
    actual.update(
        p
        for p in HERE.glob("*/*/**/*")
        if p.is_file() and p.suffix in {".tex", ".png", ".pdf"}
    )
    allowed_missing = {HERE / f"{args.update}.pdf"} if args.update else set()
    require(
        actual - files == set() and files - actual <= allowed_missing,
        f"Unlisted or missing manuscript files: {sorted(files ^ actual)}",
    )
    ignore = entries[args.update] if args.update else set()
    previous = {}
    for line in SUMS.read_text().splitlines():
        digest, path = line.split("  ", 1)
        require(path not in previous, f"Duplicate digest for {path}")
        previous[path] = digest
    expected = {}
    for f in sorted(files):
        path = f.relative_to(HERE).as_posix()
        if f not in ignore:
            expected[path] = hashlib.sha256(f.read_bytes()).hexdigest()
    old = {
        p: h
        for p, h in previous.items()
        if not args.update
        or not (p.startswith(args.update + "/") or p == args.update + ".pdf")
    }
    changed = sorted(
        k for k in old.keys() | expected.keys() if old.get(k) != expected.get(k)
    )
    require(not changed, "Check manuscript hashes for " + ", ".join(changed))
    if args.update:
        target = HERE / f"{args.update}.pdf"
        require(not target.is_symlink(), f"Refusing symbolic link {target}")
        pdf = rebuild(args.update, args.offline)
        target.write_bytes(pdf)
        for f in ignore:
            expected[f.relative_to(HERE).as_posix()] = hashlib.sha256(
                f.read_bytes()
            ).hexdigest()
        SUMS.write_text(
            "".join(f"{expected[k]}  {k}\n" for k in sorted(expected, key=Path))
        )
    count = local_links()
    if args.rebuild:
        for key in entries if paper == "all" else [paper]:
            new = rebuild(key, args.offline)
            old_pdf = (HERE / f"{key}.pdf").read_bytes()
            require(
                page_text(new) == page_text(old_pdf), f"Page text differs for {key}"
            )
            print("Rebuilt", key, flush=True)
    print(f"PASS {len(entries)} manuscripts, {len(files)} files, {count} local links")
    print("Lean was not run. See research/verification.md for the kernel check.")


if __name__ == "__main__":
    main()
