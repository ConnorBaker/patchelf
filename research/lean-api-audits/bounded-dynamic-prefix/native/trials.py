"""Interleave native binaries, checking each actual result and emitted checksum."""
from pathlib import Path
import argparse
import itertools
import json
import os
import random
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("root", type=Path)
parser.add_argument("core", type=int)
parser.add_argument("--linked", action="store_true")
args = parser.parse_args()
root = args.root.resolve()
os.sched_setaffinity(0, {args.core})
inputs = root / ("linked" if args.linked else "fixtures")
cases = json.loads((inputs / "cases.json").read_text())

def expected(family, c, variant):
    n, stop, width, kind = c["n"], c["stop"], c["width"], c["kind"]
    if family == "cli":
        failures = {"empty": "expected one section DYNAMIC", "first": "expected one runtime coordinate",
                    "none": "unterminated DYNAMIC", "partial": "partial DYNAMIC record"}
        if args.linked:
            if kind == "first":
                return "path:"
            failures = {"empty": "unterminated dynamic table", "none": "unterminated dynamic table",
                        "partial": "invalid dynamic extent"}
        return ("error:" + failures[kind] if kind in failures
                else "path:" + ("bravo" if variant else "alpha"))
    if kind == "partial" and family != "permissive":
        return "error:" + ("partial DYNAMIC record" if family == "printRows" else "invalid dynamic extent")
    if kind in {"empty", "none"} and family != "permissive":
        return "error:" + ("unterminated DYNAMIC" if family == "printRows" else "unterminated dynamic table")
    last = 0 if stop == 0 else (5, 10, 29)[stop-1] if stop <= 3 else 1
    first = 0 if stop == 0 else 0x400000 + 256 + width + 16
    return f"rows:{stop}:{first}:{last}"

families = ["cli"] if args.linked else ["dense", "printRows", "cli", "permissive"]
jobs = list(itertools.product(families, cases))
results = []
for round_no in range(6):
    random.Random(1723 + round_no).shuffle(jobs)
    for ordinal, (family, label) in enumerate(jobs):
        c = cases[label]
        slow = c["kind"] in {"late", "none"}
        reps = max(1, 4096 // max(c["n"], 1)) if slow else (256 if family == "cli" else 2048)
        sides = ["old", "new"] if (round_no + ordinal) % 2 == 0 else ["new", "old"]
        for side in sides:
            command = [root/side/"bench", family, inputs/(label+".0"), inputs/(label+".1"),
                       str(c["width"]), str(reps)]
            result = subprocess.run(command, text=True, capture_output=True, timeout=90, check=True)
            left, right, *blocks = result.stdout.splitlines()
            assert [left, right] == [expected(family, c, k) for k in (0, 1)]
            assert len(blocks) == 3
            for block, values in enumerate(blocks):
                wall, cpu, checksum = map(int, values.split())
                results.append(dict(side=side, round=round_no, family=family,
                                    case=label, block=block, reps=reps, wall=wall, cpu=cpu, checksum=checksum))
name = "linked.json" if args.linked else "native.json"
(root/name).write_text(json.dumps(results, separators=(",",":")))
