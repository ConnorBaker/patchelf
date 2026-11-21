"""Reconcile both compiler graphs against Git, their predecessor and the normal Lake build."""
from pathlib import Path
import argparse, functools, gzip, hashlib, json, subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("repository", type=Path)
p.add_argument("--native-commit",default=None,help="use this immutable normal-build packet in place of the adjacent native-commit file")
args = p.parse_args()
here = Path(__file__).resolve().parent
def read_git(rev, path):
    return subprocess.check_output(["git","-C",args.repository,"show",f"{rev}:{path}"])
def prior(rev, name):
    paths = subprocess.check_output(["git","-C",args.repository,"diff-tree","--no-commit-id","--name-only","-r",rev],text=True).splitlines()
    [path] = [s for s in paths if s.endswith("/"+name)]
    return read_git(rev, path)
def table(data):
    return json.loads(gzip.decompress(data))
def normalise(rows):
    return {k:{**v,"facets":{**v["facets"],**({".olean":v["artifact"]} if "artifact" in v else {})}} for k,v in rows.items()}
def sha(data):
    return hashlib.sha256(data).hexdigest()
product="c92c8d1436b2352795c68f6a4abe5803fe658df2"
native_pin=args.native_commit or (here/"native-commit").read_text().strip()
native=table(prior(native_pin,"bindings.json.gz"))
assert native["revision"]==product
graphs={}
out={}
for label,folder,rev in [("public",here,"2b0a83e56"),("cache",here/"cache","01cff6353")]:
    new=normalise(table((folder/"bindings.json.gz").read_bytes()))
    prior_root="research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-eff95d105/"
    old=normalise(table(read_git("c2482cdb4",prior_root+("cache/" if label=="cache" else "")+"bindings.json.gz")))
    assert new.keys()==old.keys()
    assert sorted(k for k in new if new[k]["source"]!=old[k]["source"])==["Patchelf.Elf.GrowEOF","Patchelf.Elf.MixedPathSpelling"]
    @functools.lru_cache(None)
    def closure(k):
        return {k}.union(*(closure(d) for d in new[k]["direct"]))
    normal=sorted(new.keys() & native["roots"].keys())
    for k,r in new.items():
        assert r["direct"].keys()==old[k]["direct"].keys()
        assert all(new[d]["facets"][".olean"]==h for d,h in r["direct"].items())
        if k in normal:
            assert closure(k)-{k}==set(native["setups"][k]["imports"])
            if k.startswith("Patchelf"):
                source="lean/"+k.replace(".","/")+".lean"
                assert r["source"]==native["sources"][source]==sha(read_git(product,source))
    out[label]=dict(modules=len(new),research=len(new)-len(normal),edges=sum(len(r["direct"])for r in new.values()),
                    physical=sum(r["physical"] for r in new.values()),nonblank=sum(r["nonblank"] for r in new.values()),
                    hashRecords=sum(1+len(r["facets"]) for r in new.values()),normalSetupMatch=len(normal),
                    normalInterfaceMatch=sum(new[k]["facets"][".olean"]==native["roots"][k]for k in normal),
                    otherNormalLibrarySources=sorted(native["roots"].keys()-new.keys()),
                    transitiveResearchClientsOfChangedSource=sorted(k for k in new.keys()-set(normal) if {"Patchelf.Elf.MixedPathSpelling","Patchelf.Elf.GrowEOF"} & closure(k)))
    graphs[label]=new
a,b=graphs.values()
def own(r):
    return (r["source"],r["direct"],r["facets"])
overlap=a.keys()&b.keys()
shared={k for k in overlap if own(a[k])==own(b[k])}
assert all(a[k]["direct"].keys()<=shared for k in shared)
assert sorted(overlap-shared)==["ModeChain","ModeVirtualFrame"]
out["shared"]={"completeIdentical":len(shared),"distinct":sorted(overlap-shared)}
for name in ["native.json","decisions.json"]:
    assert json.loads((here/"cache"/name).read_bytes())==json.loads(prior("01cff6353",name))
for name in ["width.log","crossed.log"]:
    assert (here/name).read_bytes()==prior("2b0a83e56",name)
print(json.dumps(out,indent=2))
