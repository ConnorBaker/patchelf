"""Verify every source/interface and actual edge on supplied tiers; reject mismatched donors."""
import argparse, concurrent.futures, gzip, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for s in ["sdk-bin","public","cache"]:p.add_argument("--"+s,type=Path,required=True)
a=p.parse_args();sdk=a.sdk_bin.resolve();here=Path(__file__).resolve().parent
for root,where,roots in [(a.public,here,["ThreeCommands","PackageCommands","PublicFile","GroupMain","Standalone","PublicFamily","WidthPublication","CrossedCommand","CrossedSource"]),(a.cache,here/"cache",["OrdinaryCacheSource","Primary","EraseAfterSource"])]:
    root=root.resolve()
    env=dict(os.environ,LEAN_PATH=str(root),PATH=str(sdk)+":"+os.environ["PATH"])
    graph=json.load(gzip.open(where/"bindings.json.gz"))
    def check(k):
        f=Path(*k.split("."));r=graph[k];want={".lean":r["source"],**r["facets"]}
        if "artifact" in r:want[".olean"]=r["artifact"]
        for suffix,digest in want.items():
            assert hashlib.sha256((root/f).with_suffix(suffix).read_bytes()).hexdigest()==digest,(k,suffix)
        paths=subprocess.check_output([sdk/"lean","--deps",f.with_suffix(".lean")],cwd=root,env=env,text=True).splitlines()
        got={".".join(t.relative_to(root).with_suffix("").parts):hashlib.sha256(t.read_bytes()).hexdigest() for line in paths if (t:=Path(line)).is_relative_to(root)}
        assert got==r["direct"],k
    with concurrent.futures.ThreadPoolExecutor(max_workers=4)as pool:list(pool.map(check,graph))
    subprocess.run([sdk/"leanchecker",*roots],cwd=root,env=env,check=True)
    print(f"PASS {len(graph)} source records and {sum(len(r['direct']) for r in graph.values())} edges; {len(roots)} kernels")
