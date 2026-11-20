"""Count the final public and independently verified module sets without rebuilding Lean."""
import argparse
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--catalogue", type=Path, default=Path(__file__).with_name("verified-imports.json"))
args = parser.parse_args()
records = json.loads(args.catalogue.read_text())["modules"]
def closure(names):
    seen = set()
    pending = list(names)
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(records[name]["imports"])
    return seen

def tally(names):
    return {"modules":len(names), "physical":sum(records[m]["physical"] for m in names),
            "nonblank":sum(records[m]["nonblank"] for m in names)}

def measure(names):
    split = {}
    for group in ["production","research","generated_verification","external_cli"]:
        split[group] = tally([n for n in names if records[n]["group"] == group])
    return {"selected": sorted(names), "by_kind":split,
            "project":tally([n for n in names if records[n]["group"] != "external_cli"])}

roots = {"production_command":["Patchelf.Main"], "source_admission":["JointOrdinarySource"],
         "public_theorem":["NativePublic"], "retained_result":["RetainedAtResult"],
         "executable_witness":["CertifiedWitness"]}
groups = {}
public = set()
for label, endpoints in roots.items():
    selected = closure(endpoints)
    generated = [m for m in selected if records[m]["group"] == "generated_verification"]
    if generated:
        raise ValueError(f"unregistered source in {label}: {generated}")
    groups[label] = dict(roots=endpoints, **measure(selected))
    public.update(selected)
groups["public_union"] = measure(public)
groups["outside_public_union"] = measure(set(records) - public)
groups["additional_built_research_and_audits"] = measure(
    {n for n, record in records.items() if record["group"] in {"generated_verification", "research"}} - public)
groups["all_built_research_and_audits"] = measure(
    {n for n, record in records.items() if record["group"] in {"generated_verification", "research"}})
groups["all_independent_build_modules"] = measure(set(records))
print(json.dumps(groups,sort_keys=True,indent=2))
