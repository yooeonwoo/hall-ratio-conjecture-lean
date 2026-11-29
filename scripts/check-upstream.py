#!/usr/bin/env python3
"""Compare the exact declaration bytes against the pinned Formal Conjectures revision."""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path(sys.argv[1])
REVISION = "f606af160664c5a10952e9a957b100a1cd45bbeb"


def upstream(path):
    return subprocess.check_output(["git", "-C", UPSTREAM, "show", REVISION + ":" + path])


def extract(data, pattern):
    matches = re.findall(pattern, data, re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise SystemExit(f"Expected one declaration for {pattern!r}, found {len(matches)}")
    return matches[0]


def compare(name, pattern, reference, paths):
    original = extract(reference, pattern)
    for path in paths:
        if extract((ROOT / path).read_bytes(), pattern) != original:
            raise SystemExit(f"Mismatch for {name} in {path}")
        print(f"Identical ({len(original)} bytes): {name} in {path}")


reference = upstream("FormalConjectures/Paper/HallRatioConjecture.lean")
fractional = upstream("FormalConjecturesForMathlib/Combinatorics/SimpleGraph/FractionalChromaticNumber.lean")
defs = ["Challenge.lean", "HallRatioConjecture/Defs.lean"]
print("Formal Conjectures revision", REVISION)
for decl, source in [
    ("structure IsFractionalColoring", fractional),
    ("def fractionalColoringWeights", fractional),
    ("noncomputable def fractionalChromaticNumber", fractional),
    ("noncomputable def hallRatio", reference),
]:
    compare(decl, b"^" + re.escape(decl.encode()) + rb"\b.*?(?=\n\n)", source, defs)
for name in json.loads((ROOT / "comparator.json").read_text())["theorem_names"]:
    local = name.split(".", 1)[1]
    module = ("HallRatioConjecture/Bounds.lean" if local.endswith("hallRatio_le_fractionalChromaticNumber")
              else "HallRatioConjecture.lean")
    compare(name, b"^theorem " + re.escape(local.encode()) + rb"(?=[ \n]).*? := by",
            reference, ["Challenge.lean", module])
