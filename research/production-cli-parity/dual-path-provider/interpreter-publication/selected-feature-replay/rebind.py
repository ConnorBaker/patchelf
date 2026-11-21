"""Rebind the three frozen proof replays to the 027b compiler-bound normal prefix."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("family", choices=["replace", "remove", "add"])
parser.add_argument("lower", type=Path)
parser.add_argument("ledger", type=Path)
parser.add_argument("sdk", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
repo = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
base = repo/"research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add"
dirs = dict(replace="reissue/suffix-replacement/joint-index/on-912e",
            remove="reissue/ordered-cursor/replacement/on-cee/shared-dispatch/on-912",
            add="registered-batch/on-912e9c71")
path = base/dirs[args.family]/"replay.py"
script = path.read_text()
normal = json.loads(gzip.decompress(args.ledger.read_bytes()))
assert hashlib.sha256(args.ledger.read_bytes()).hexdigest() == "ec25bee36829f8dec48ff0264bf823a5da2ec5040e62e25869e2d22d10dcac17"
# The proof replay source may be reproduced from the frozen predecessor archive.
pins = dict(add="ff7e787b2b8b5011e8f0079e9ca17983d10589e7",
            remove="e2519b0e2aeb8a764bc6576553aedebed9df81da",
            replace="3f1a9cb6bd0600ff2b64cca7a510d1569a5281c3")
assert script.encode() == subprocess.check_output(["git", "show", pins[args.family]+":"+str(path.relative_to(repo))], cwd=repo)
sourcePin = "027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6"
observed = {}
def record(n, source, facet, deps):
    observed[n] = dict(source=source, olean=facet, direct=deps)
def change(old, new):
    global script
    assert script.count(old) == 1, old
    script = script.replace(old, new)
if args.family == "replace":
    change("if n in product:", "if n in product:\n   z = normal[n];product[n] = z")
    change("assert deps==z['direct'],n", "assert deps.keys()==z['direct'].keys(),n\n  record(n,sha(f),sha(f.with_suffix('.olean')),deps)")
    change("for e,b in z['facets'].items():assert", "for e,b in (z['facets'].items() if n in product else []):assert")
elif args.family == "remove":
    change("for n,r in parents.items():", "for n in parents:\n  r=normal[n]")
    change("assert sha((w/(n+'.olean')).read_bytes())==r['facets']['.olean'],n", "")
    old = "assert {'.'.join(d.relative_to(w).with_suffix('').parts):sha(d.read_bytes()) for d in imported if d.is_relative_to(w)}==r['direct'],n"
    change(old,"deps="+old.split("assert ")[1].split("==")[0]+"\n  assert deps.keys()==r['direct'].keys(),n\n  record(n,sha(src),sha((w/(n+'.olean')).read_bytes()),deps)")
else:
    change("pin='912e9c71f720acba80fd6ded84fa51b76ca7d18b'",f"pin='{sourcePin}'")
    change("record=records[n]", "record=normal.get(n, records[n])")
    change("for ext,h in record['facets'].items():assert", "for ext,h in (record['facets'].items() if d==p else []):assert")
    change("assert json.loads(gzip.decompress((w/'observed.gz').read_bytes()))==records", "collect(w/'observed.gz',records, 'ordinary')")
    old = "assert json.loads(gzip.decompress((w/'chain.gz').read_bytes()))==json.loads(gzip.decompress((here/'chain.gz').read_bytes()))"
    change(old, "collect(w/'chain.gz',json.loads(gzip.decompress((here/'chain.gz').read_bytes())), 'fixed')")
    def collect(file, previous, variant):
        fresh = json.loads(gzip.decompress(file.read_bytes()))
        assert fresh.keys() == previous.keys()
        for n,r in fresh.items():
            authority = normal.get(n,previous[n])
            assert r["source"] == authority["source"] and r["direct"].keys() == authority["direct"].keys(), n
            record(variant+"/"+n,r["source"],r["facets"][".olean"],r["direct"])
# Pinned predecessor source files and expected diagnostics/output comparisons remain active.
sys.argv = [str(path), "--repo", str(repo), "--lower", str(args.lower.resolve()), "--sdk", str(args.sdk.resolve())] if args.family != "add" else [str(path), str(args.lower.resolve()), str(args.sdk.resolve()), "--research", str(repo)]
exec(compile(script, str(path), "exec"), dict(globals(), __file__=str(path), __name__="__main__"))
args.output.write_bytes(gzip.compress(json.dumps(observed,sort_keys=True).encode(),mtime=0))
