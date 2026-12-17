#!/usr/bin/env python3
"""Find checked Lean declarations by full name, suffix or substring."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("name", help="exact name, e.g. Paper.constants, or part of a name")
p.add_argument(
    "--paths",
    action="store_true",
    help="display dependency paths tested by the verifier",
)
p.add_argument(
    "--imports",
    action="store_true",
    help="show direct project imports of the source module",
)
args = p.parse_args()
report = json.loads((ROOT / "checks/verification.json").read_text())
files = {file.stem: file for file in (ROOT / "lean").glob("*/*.lean")}
for path in report["sources"]:
    path = Path(path)
    if path.parts[0] == "research":
        continue
    parts = (
        path.parts[1:]
        if path.parts[0] in ("vendor", "explicit", "lower")
        else path.parts
    )
    key = ".".join(parts).removesuffix(".lean")
    files[key] = ROOT.parent / path
locations = report["locations"]
word = args.name.casefold()
matches = [
    e for e in locations if e.casefold() == word or e.casefold().endswith("." + word)
]
if not matches:
    matches = [e for e in locations if word in e.casefold()]
if not matches:
    raise SystemExit("No matching name among the selected entries")
for e in sorted(matches):
    m = locations[e]
    file = files[m]
    short = e.rsplit(".", 1)[-1]
    lines = file.read_text().splitlines()
    pattern = re.compile(
        r"\b(?:theorem|lemma|def|structure|abbrev|inductive)\s+(?:[\w.]+\.)?"
        + re.escape(short)
        + r"(?![\w'])"
    )
    nums = [str(i) for i, line in enumerate(lines, 1) if pattern.search(line)]
    line = (":" + nums[0]) if len(nums) == 1 else ""
    print(e)
    print("  " + str(file.relative_to(ROOT.parent)) + line)
    if args.imports:
        print(
            "  Direct imports:",
            ", ".join(report["dependencies"][m]) or "(no project imports)",
        )
    if args.paths:
        for a, b in report["tested_paths"].items():
            if e == a or e == b:
                print("  " + a + " -> ... -> " + b)
