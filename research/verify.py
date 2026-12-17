#!/usr/bin/env python3
"""Verify the combined Lean collection. Run from the repository root.

    python3 research/verify.py --check-files
    lake exe cache get
    lake env python3 research/verify.py

Only pinned third-party dependencies may be prebuilt. Project modules are
compiled from scratch in a new directory. Python 3.9 or newer is required.
"""

import argparse
import concurrent.futures as cf
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires Python without -O or -OO")

here = Path(__file__).resolve().parent
root = here.parent
sys.path.insert(0, str(root))
import verify as release  # noqa: E402

assert Path(release.__file__).resolve() == root / "verify.py"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=3, help="parallel Lean processes")
parser.add_argument(
    "--check-files",
    action="store_true",
    help="only compare source and record digests, without running Lean",
)
parser.add_argument(
    "--track",
    choices=sorted(d.name for d in (here / "lean").iterdir() if d.is_dir()),
    help="verify a topic and its dependencies",
)
parser.add_argument(
    "--output", type=Path, help="save a fresh report and the Lean output here"
)
parser.add_argument(
    "--record",
    action="store_true",
    help="maintainers only, generate the reference record after a complete replay",
)
args = parser.parse_args()
if args.jobs < 1 or (args.record and (args.track or args.check_files)):
    parser.error("use positive job counts and record only full proof runs")
jobs = args.jobs
record = here / "checks" / "verification.json"
allowed = set(release.ALLOWED)
modpath, digest = release.modpath, release.sha


def locate():
    """Retain the release's exact module inventory, then add each extension once."""
    groups = release.inventory(root)
    files = {}
    for group, folder in [
        ("vendor", "vendor"),
        ("lower", "lower"),
        ("upper", ""),
        ("explicit", "explicit"),
        ("release", "explicit"),
    ]:
        for name in groups[group]:
            files[name] = root / folder / modpath(name)
    assert len(files) == 242
    for file in sorted((here / "lean").rglob("*.lean")):
        if (
            file.stem in files
            or file.is_symlink()
            or file.parent.parent != here / "lean"
        ):
            raise ValueError("Duplicate or misplaced file " + str(file))
        modpath(file.stem)
        files[file.stem] = file
    return files


modules = locate()
endpoints = (here / "endpoints.txt").read_text().split()
assert endpoints and len(set(endpoints)) == len(endpoints)
assert all(re.fullmatch(r"[\w.']+", name) for name in endpoints)
vendor = set()
requires = {}
for name, file in modules.items():
    source = file.read_text()
    imports = re.findall(
        r"^(?:public |meta |all )*import (?:all )?([\w.]+)", source, re.MULTILINE
    )
    requires[name] = set(imports).intersection(modules)
    if file.is_relative_to(root / "vendor"):
        vendor.add(name)
    if file.is_relative_to(here / "lean"):
        if re.search(
            r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*(axiom|unsafe|opaque)\s",
            source,
            re.MULTILINE,
        ):
            raise ValueError("Unexpected token in " + file.name)


def hash_all():
    return {str(p.relative_to(root)): digest(p) for p in modules.values()}


config = (
    "lakefile.toml",
    "lean-toolchain",
    "lake-manifest.json",
    "verify.py",
    "research/endpoints.txt",
    "research/verify.py",
)
configuration = {name: digest(root / name) for name in config}
if not args.record:
    expected = json.loads(record.read_text())
    assert expected["status"] == "PASS"
    assert expected["sources"] == hash_all(), "Source inventory differs from reference"
    assert expected["configuration"] == configuration, (
        "Changed verifier or configuration"
    )
    assert sorted(expected["locations"]) == sorted(endpoints)
    assert (
        sorted(expected["compiled"]) == sorted(expected["replayed"]) == sorted(modules)
    )
    assert sorted(expected["inventory"]) == sorted(modules)
    assert sorted(expected["axioms"]) == sorted(endpoints)
    assert all(set(x) <= allowed for x in expected["axioms"].values())
    assert expected["dependencies"] == {k: sorted(v) for k, v in requires.items()}
    assert all(m in modules for m in expected["locations"].values())
    if args.check_files:
        print(
            f"Matched {len(modules)} source hashes and {len(endpoints)} named entries. Lean did not run."
        )
        sys.exit(0)
    if args.track:
        needed = {
            m
            for m, path in modules.items()
            if path.parent == here / "lean" / args.track
        }
        todo = list(needed)
        while todo:
            more = requires[todo.pop()] - needed
            needed.update(more)
            todo.extend(more)
        modules = {m: f for m, f in modules.items() if m in needed}
        endpoints = [e for e in endpoints if expected["locations"][e] in needed]
        requires = {m: requires[m] for m in modules}

names = sorted(modules)
hashes = hash_all()
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version, flush=True)
assert "version 4.33.1," in version
print(
    f"Rebuilding {len(names)} modules and checking {len(endpoints)} named entries",
    flush=True,
)
report = dict(
    lean=version,
    replay_method="LeanChecker.replayFromImports",
    configuration=configuration,
    sources=hashes,
    dependencies={k: sorted(v) for k, v in requires.items()},
    compiled=[],
    replayed=[],
    axioms={},
)
# These are theorem-level dependencies. A shared import would be insufficient.
pivot = "Flagship.Containers.Routing.Universality.Pivot."
targets = [
    pivot + n
    for n in ["one_density_universal", "EdgeOrders.process", "EdgeOrders.probability"]
]
test_paths = all(t in endpoints for t in targets)
if not args.track or args.track == "universality":
    assert test_paths
with tempfile.TemporaryDirectory(prefix="research-replay-") as tmp:
    tmp = Path(tmp)
    for name, p in modules.items():
        target = tmp / modpath(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, target)
    # Keep the dependency search path, removing both the project library
    # directory and all old project oleans.
    paths = [str(tmp)]
    for raw in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if raw:
            path = Path(raw).resolve()
            if path not in (root, root / ".lake/build/lib/lean"):
                paths.append(str(path))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))

    def run(*cmd):
        p = subprocess.run(
            cmd,
            cwd=tmp,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if p.returncode:
            raise RuntimeError(" ".join(cmd) + "\n" + p.stdout)
        return p.stdout

    def compile_module(m):
        src = modpath(m)
        options = (
            [
                "-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false",
                "-Dpp.unicode.fun=true",
                "-Dexponentiation.threshold=2048",
            ]
            if m in vendor
            else ["-DwarningAsError=true"]
        )
        run("lean", "-j2", *options, "-o", str(src.with_suffix(".olean")), str(src))
        print("compiled", m, flush=True)
        return m

    with cf.ThreadPoolExecutor(jobs) as pool:
        pending = dict(requires)
        active = set()
        while pending or active:
            for m in list(pending):
                if pending[m].issubset(report["compiled"]):
                    del pending[m]
                    active.add(pool.submit(compile_module, m))
            if not active:
                raise RuntimeError("Cyclic import")
            done, active = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for f in done:
                report["compiled"].append(f.result())
    # Inventory adapted from verify.py, v1.2.0 (Apache-2.0).
    calls = (
        "\n".join("import " + n for n in names) + "\nimport Lean.Util.CollectAxioms\n"
    )

    def batches(ids, label):
        global calls
        vars = []
        for i in range(0, len(ids), 64):
            v = label + str(i)
            calls += (
                "def "
                + v
                + " : Array Lean.Name := #["
                + ",".join(chr(96) + n for n in ids[i : i + 64])
                + "]\n"
            )
            vars.append(v)
        return "#[" + ",".join(vars) + "].flatten"

    listing = batches(names, "auditModules")
    chosen = batches(endpoints, "auditChosen")
    calls += """open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let selected : Array Name := SELECTED_NAMES\n  for mod in (MODULE_NAMES : Array Name) do
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    let members := env.header.moduleData[idx.toNat]!.constNames
    let mut th := 0
    for c in members do
      let some info := env.find? c | throwError "Missing {c}"
      if info matches .axiomInfo _ then throwError "Local axiom {c}"
      if selected.contains c then logInfo m!"LOCATION {c} {mod}"
      let used ← Lean.collectAxioms c
      unless used.all allowed.contains do throwError "Unexpected dependency {c}: {used}"
      if info matches .thmInfo _ then th := th+1
    logInfo m!"AUDITED {mod}: {th} theorems, {members.size} declarations"
""".replace("MODULE_NAMES", listing)
    # Check that the optimized price estimate really occurs in the
    # transitive reference sets of the three claimed conclusions.
    if test_paths:
        calls += """set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : NameSet := (MODULE_NAMES : Array Name).foldl (fun s c => s.insert c) {}
  let t := `Flagship.Containers.Routing.RatioBound.logarithms
  for a in #[`Flagship.Containers.Routing.Universality.Pivot.one_density_universal,
      `Flagship.Containers.Routing.Universality.Pivot.EdgeOrders.process,
      `Flagship.Containers.Routing.Universality.Pivot.EdgeOrders.probability] do
    let mut pending : Array Name := #[a]
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let c := pending.back!
      pending := pending.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some i := env.getModuleIdxFor? c | continue
      if !mods.contains env.header.moduleNames[i.toNat]! then continue
      let some ci := env.find? c | throwError "Unknown {c}"
      for n in ci.getUsedConstantsAsSet do
        pending := pending.push n
    unless seen.contains t do throwError "Missing dependency {a}"
    logInfo m!"REACHES {a} {t}"
""".replace("MODULE_NAMES", listing)

    code = calls.replace("SELECTED_NAMES", chosen)
    code += "".join(
        "#check " + name + "\n#print axioms " + name + "\n" for name in endpoints
    )
    (tmp / "Audit.lean").write_text(code)
    log = run("lean", "-DwarningAsError=true", "Audit.lean")
    statements = log
    report["tested_paths"] = dict(
        re.findall(r"^REACHES (\S+) (\S+)$", log, re.MULTILINE)
    )
    if test_paths:
        assert report["tested_paths"] == dict.fromkeys(
            targets, "Flagship.Containers.Routing.RatioBound.logarithms"
        )
    report["locations"] = dict(re.findall(r"^LOCATION (\S+) (\S+)$", log, re.MULTILINE))
    rows = re.findall(
        r"AUDITED ([\w.]+): (\d+) theorems, (\d+) declarations$", log, re.MULTILINE
    )
    if {m for m, _, _ in rows} != set(names):
        raise RuntimeError(log)
    assert set(re.findall(r"^LOCATION (\S+) ", log, re.MULTILINE)) == set(endpoints)
    report["inventory"] = {
        m: dict(theorems=int(t), declarations=int(d)) for m, t, d in rows
    }
    print("All declarations audited", sum(int(d) for _, _, d in rows), flush=True)
    for name in endpoints:
        m = re.search(
            re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]", log
        )
        if m:
            ax = set(m[1].replace(" ", "").replace("\n", "").split(","))
        elif "'" + name + "' does not depend on any axioms" in log:
            ax = set()
        else:
            raise ValueError(log)
        if ax - allowed:
            raise ValueError(name + " uses " + str(ax - allowed))
        report["axioms"][name] = sorted(ax)
    print("axioms", len(endpoints), "passed", flush=True)

    # LeanChecker.replayFromImports uses the same kernel and the module's
    # imported environment. Each invocation must finish before its marker.
    def replay(i):
        batch = names[i : i + 8]
        fn = "ReplayBatch%d.lean" % i
        commands = ["import LeanChecker", "#eval do"]
        for m in batch:
            commands += [
                "  replayFromImports `" + m,
                '  IO.println "replayed ' + m + '"',
            ]
        (tmp / fn).write_text("\n".join(commands) + "\n")
        log = run("lean", "-j2", "-DwarningAsError=true", fn)
        if re.findall(r"^replayed ([\w.]+)$", log, re.MULTILINE) != batch:
            raise RuntimeError(log)
        print(log, flush=True, end="")
        return batch

    with cf.ThreadPoolExecutor(min(jobs, 3)) as pool:
        for batch in pool.map(replay, range(0, len(names), 8)):
            report["replayed"].extend(batch)
    assert hashes == hash_all()
    assert set(names) == set(report["compiled"]) == set(report["replayed"])
    report["compiled"].sort()
    report["status"] = "PASS"
    if not args.record:
        for key in ("locations", "inventory", "axioms"):
            assert set(report[key]) == (
                set(names) if key == "inventory" else set(endpoints)
            )
            assert all(
                expected[key][name] == val for name, val in report[key].items()
            ), key
        assert report["tested_paths"] == (
            expected["tested_paths"] if test_paths else {}
        )
    content = json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / "verification.json").write_text(content)
        (args.output / "statements.txt").write_text(statements)
    if args.record:
        record.parent.mkdir(parents=True, exist_ok=True)
        record.write_text(content)
    print("PASS", len(names), "modules", len(endpoints), "named entries")
