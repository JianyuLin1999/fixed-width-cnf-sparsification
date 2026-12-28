"""Recompute the finite examples and compare their exact transcripts."""

import argparse
import os
import subprocess
import sys
from pathlib import Path

if sys.version_info < (3, 10) or not __debug__:
    raise SystemExit("Use Python >=3.10 without -O")
root = Path(__file__).resolve().parent
tests = (
    "test_folded",
    "lifts",
    "implicants",
    "confidence",
    "spectrum",
    "omit",
    "jointrace",
    "traceslack",
    "seventeen",
    "fourcube",
    "erasure",
    "delay",
    "correction",
    "universality",
    "restriction",
    "centers",
    "transport",
    "stretch",
    "crossing",
    "traces",
    "formulas",
    "twotime",
    "optimal",
    "intervals",
    "degree",
    "codegrees",
    "persistence",
    "rounding",
    "barrier",
    "quota",
    "core_cases",
    "multiplicity",
    "stars",
    "dyad",
    "ranktwo",
    "transport_pairs",
)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument(
    "--record",
    action="store_true",
    help="maintainers only, replace all reference outputs after a successful run",
)
parser.add_argument("--only", choices=tests)
args = parser.parse_args()
if args.only and args.record:
    parser.error("record requires a complete run")
transcripts = {}
for test in tests:
    if args.only and test != args.only:
        continue
    print("Running", test, flush=True)
    text = subprocess.check_output(
        [sys.executable, "-B", test + ".py"],
        cwd=root,
        env={**os.environ, "PYTHONHASHSEED": "0"},
        text=True,
    )
    target = root / "expected" / (test + ".txt")
    if args.record:
        transcripts[target] = text
    elif text != target.read_text():
        raise SystemExit("Output differs from " + str(target) + "\n" + text)
    print(text, end="")
for path, text in transcripts.items():
    path.parent.mkdir(exist_ok=True)
    path.write_text(text)
print("PASS", 1 if args.only else len(tests), "finite checks")
