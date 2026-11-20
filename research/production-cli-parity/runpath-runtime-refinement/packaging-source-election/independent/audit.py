"""Compare physical build trees to the reviewed source authorities, dependency graph and compile order."""
import argparse,concurrent.futures,functools,gzip,hashlib,json,os,subprocess
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
for arg in ("old","new","records","lake","mathlib"):parser.add_argument("--"+arg,type=Path,required=True)
a=parser.parse_args(); here=Path(__file__).resolve().parent.parent
load=lambda p:json.loads(gzip.decompress(p.read_bytes()) if p.suffix==".gz" else p.read_bytes())
sha=lambda data:hashlib.sha256(data).hexdigest()
base=load(here.parent/"packaging-observation-concision/independent/final-sources.json.gz")
sel=load(here/"source-bindings.json.gz");changes=load(here/"edits.json")
g=sel["modules"];raw=load(a.records);assert g.keys()==base.keys()==raw.keys()
assert sha((a.old/"bound.json").read_bytes())==sel["parent_bound_sha256"]
@functools.cache
def cone(n):return {n}.union(*(cone(x) for x in g[n]["direct"]))
def deps(n):
    f=a.new/"source"/(n+".lean")
    out=subprocess.run([a.lake.resolve(),"env","lean","--deps",f.resolve()],cwd=a.mathlib,env=dict(os.environ,LEAN_PATH=str((a.new/"imports").resolve())),text=True,capture_output=True,check=True)
    return n,sorted({Path(x).stem for x in out.stdout.splitlines() if Path(x).stem in g})
with concurrent.futures.ThreadPoolExecutor(3) as pool:confirmed=dict(pool.map(deps,changes))
fresh=set();lines={}
for n,r in g.items():
    old=(a.old/"source"/(n+".lean")).read_bytes(); new=(a.new/"source"/(n+".lean")).read_bytes()
    assert sha(old)==base[n]["source"] and sha(new)==r["src"]
    assert r["src"]==(changes[n]["after"] if n in changes else base[n]["source"])
    assert sha((a.old/"imports"/(n+".olean")).read_bytes())==base[n]["artifact"]
    assert sha((a.new/"imports"/(n+".olean")).read_bytes())==r["artifact"]
    assert all(raw[n][k]==v for k,v in r.items())
    assert sorted(r["direct"])==confirmed.get(n,sorted(base[n]["deps"]))
    assert r["token"]==sha(json.dumps([sel["parent_bound_sha256"],r["src"],r["direct"]],sort_keys=True).encode())
    assert r["direct"]=={x:[g[x]["artifact"],g[x]["token"]] for x in base[n]["deps"]}
    parents=cone(n)-{n}
    if cone(n) & changes.keys():
        assert r["route"]=="compile"
        assert all(g[x]["end"]<=r["start"] for x in parents if g[x]["route"]=="compile")
        fresh.add(n)
    else:assert r["route"]=="parent" and r["artifact"]==base[n]["artifact"]
    lines[n]=[len(new.splitlines()),sum(bool(l.strip()) for l in new.splitlines())]
def cost(c):return [len(c),*(sum(lines[n][i] for n in c) for i in (0,1))]
costs=load(here/"costs.json")["candidate"]
assert {n:cost(cone(n)) if n!="full_catalogue" else cost(g.keys()) for n in costs}==costs
print(json.dumps(dict(catalogue=len(g),fresh=len(fresh),inherited=len(g)-len(fresh),direct=sum(len(r['direct']) for r in g.values()),fresh_transitive=sum(len(cone(n))-1 for n in fresh),changed_imports_compiler=confirmed,costs=costs),indent=2))
