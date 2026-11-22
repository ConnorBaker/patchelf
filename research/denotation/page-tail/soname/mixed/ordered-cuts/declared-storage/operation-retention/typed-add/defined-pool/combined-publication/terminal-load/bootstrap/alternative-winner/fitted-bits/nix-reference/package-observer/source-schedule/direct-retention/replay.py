"""Replay against the earlier authenticated 151+registered-SET product/reader tiers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

Q=Path(__file__).resolve().parent
S=Q.parent
RESEARCH=next(x for x in Q.parents if x.name=="research")
OS=RESEARCH/"production-cli-parity/ordinary-print-rpath/joint-elected/ordered-os-payloads/evidence/slice-reuse/OSPathFrame.lean"
NAMES="OSPathFrame ProgramBacking AllocationBacking RelocationFields DirectRetention RetentionCase".split()
SOURCE=Path("/nix/store/902qbyjwb8saym3b589njx7nsqifaajc-patchelf-stored-libz-package/libz.so.1")
DELIVERED=Path("/nix/store/4xqbp717bn2dgd3jw10h7fwj0ghh5dgp-patchelf-stored-libz-package/libz.so.1")
KEY=b"sdfjjsa4m5m5pddbg7qqd7zymszfpnm3"
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def gz(p): return json.load(gzip.open(p))
def check(d,sdk,tiers,installed,delivered):
    earlier=runpy.run_path(str(S/"returned-file/replay.py"))
    base=earlier["bootstrap"]
    changed=earlier["product"]["recompiled"]
    auth=earlier["proof"]["new"]
    graph=base|changed|auth
    facets=gz(S.parents[2]/"ordinary-source/parent-vm.json.gz")["facets"] | {n:r["facets"] for n,r in changed.items()} | {n:{".olean":r["olean"]} for n,r in auth.items()}
    assert sha(sdk/"lean")==earlier["product"]["sdk"]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in [d,*tiers]),PATH=str(sdk)+":"+os.environ["PATH"])
    def cmd(*args): return sp.check_output(args,cwd=d,env=env,text=True)
    bounds={}
    for n in NAMES:
        f=d/(n+".lean")
        shutil.copyfile(OS if n=="OSPathFrame" else Q/(n+".lean"),f)
        cmd(sdk/"lean","-DwarningAsError=true","-o",n+".olean",f.name)
        paths=cmd(sdk/"lean","--deps",f.name).splitlines()
        deps=sorted({str(Path(x).relative_to(t).with_suffix("")).replace("/",".") for x in paths for t in [d,*tiers] if Path(x).is_relative_to(t)})
        r=dict(source=sha(f),physical=len(f.read_bytes().splitlines()),direct=deps,
               facets={s:sha(d/(n+s)) for s in [".olean",".olean.private",".olean.server",".ir"] if (d/(n+s)).exists()})
        bounds[n]=r;graph[n]=r
    def closure(roots):
        visited=set()
        while roots:
            visited.update(roots)
            roots={n for k in roots for n in graph[k]["direct"]}-visited
        return visited
    used=closure({"Patchelf.Main","RetentionCase"})
    for n in sorted(used-set(bounds)):
        for ext,digest in facets[n].items():
            if ext==".lean": continue
            rel=n.replace(".","/")+ext
            p=next((t/rel for t in tiers if (t/rel).exists()),None)
            assert p and sha(p)==digest,(n,ext,p)
    def count(*roots):
        seen=closure(set(roots))
        return [len(seen),sum(graph[n]["physical"] for n in seen),sum(len(graph[n]["direct"]) for n in seen)]
    audit=("import RetentionCase\nimport Lean\nopen Lean Elab Command\nrun_elab do\n"
           "  let env ← getEnv\n  let owners := ["+",".join("`"+n for n in NAMES)+"].filterMap env.getModuleIdx?\n"
           f'  unless owners.length == {len(NAMES)} do throwError "missing module"\n'
           '  let mut count := 0\n  for (key,_) in env.constants.toList do\n    if (env.getModuleIdxFor? key).any owners.contains then\n'
           '      let a ← Lean.collectAxioms key\n      unless a.all (fun v => #[``propext,``Classical.choice,``Quot.sound].contains v) do throwError "axiom {key}: {a}"\n'
           '      count := count+1\n  logInfo m!"audited {count} declarations"\n')
    (d/"Audit.lean").write_text(audit)
    std=cmd(sdk/"lean","-DwarningAsError=true","Audit.lean").strip()
    cmd(sdk/"leanchecker","DirectRetention","RetentionCase")
    originals=earlier["cases"](d)
    sp.run([sys.executable,"-B",S.parent.parent/"make.py",d],cwd=RESEARCH.parent,check=True,stdout=sp.DEVNULL)
    for k in ("last31","all32"):originals[k]=d/(k+".so")
    originals.pop("header")
    originals["registered-libz"]=installed
    results={}
    for k,src in originals.items():
        raw=src.read_bytes()
        va=330925 if k=="registered-libz" else raw.index(KEY)
        trace=cmd(sdk/"lean","-DwarningAsError=true","--run","RetentionCase.lean",src,str(va),"191" if k=="registered-libz" else "127",
                  *([delivered] if k=="registered-libz" else [])).splitlines()
        results[k]=dict(source=sha(src),address=va,lines=[s.replace(str(src),k).split(" costNS=")[0] for s in trace])
    return dict(productBase="15113183d0e1407909d782276815249138fb1c73",productPatch=(S/"flags.patch").name,sdk=sha(sdk/"lean"),
                std=std,bounds=bounds,cost={",".join(roots):count(*roots) for roots in [
                    ["Patchelf.Main"],["Patchelf.Main","FreeCell"],["Patchelf.Main","FreeCell","DirectRetention"],
                    ["DirectRetention"],["RetentionCase"]]},sourceControlledCases=results,registeredOutput=sha(delivered))
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("sdk",type=Path)
    ap.add_argument("tiers",type=Path,nargs="+",help="Verified final reader, integrated, and flat 151 product search tiers")
    ap.add_argument("--installed",type=Path,default=SOURCE);ap.add_argument("--delivered",type=Path,default=DELIVERED)
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="original-relocation-proof-") as d:
        result=check(Path(d),a.sdk.resolve(),[p.resolve() for p in a.tiers],a.installed.resolve(),a.delivered.resolve())
        print(json.dumps(result,indent=2))
