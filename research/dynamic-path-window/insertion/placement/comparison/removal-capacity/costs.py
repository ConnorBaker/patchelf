"""Count unique project sources imported by each comparison endpoint."""
import json
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
parent = Path(sys.argv[1])
with (parent / "manifest.json").open() as f:
    old = json.load(f)["modules"]
with (here / "sources.json").open() as f:
    new = json.load(f)["modules"]
modules = old | new
endpoints = {
    "fixed_runtime": ["FixedRootRemoval"], "compact_runtime": ["SameRootShrink"],
    "fixed_checked_caller": ["CheckedGapInsertion", "FixedRootRemoval"],
    "compact_checked_caller": ["CheckedGapInsertion", "SameRootShrink"],
    "fixed_prefix": ["FixedRemovalMeaning"], "compact_readDynamic": ["ShrinkDynamicRead"],
    "compact_context": ["ShrinkObserver"], "compact_both": ["ShrinkDynamicRead", "ShrinkObserver"],
    "compact_both_and_qualifier": ["ShrinkDynamicRead", "ShrinkContextAdmission"],
    "portable_DRIVERS_and_proofs": ["ShrinkDynamicRead", "ShrinkPolicyRun", "TrailingSlotClient"],
}


def count(names):
    files = [(here if name in new else parent) / modules[name]["file"] for name in names]
    lines = [line for p in files for line in p.read_text().splitlines()]
    return {"modules": len(files), "physical": len(lines), "nonblank": sum(bool(s.strip()) for s in lines)}


report = {}
for label, roots in endpoints.items():
    pending = roots.copy()
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(modules[name]["dependencies"])
    report[label] = {"roots": roots, "total": count(seen), "outside_parent": count(seen - old.keys())}
print(json.dumps(report, indent=2))
