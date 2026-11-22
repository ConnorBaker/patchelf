"""Authenticate the complete 92d native parent and rebuild only the d111 VM reverse closure."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import runpy
import shutil
import subprocess
import sys
import tempfile
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p/"research/current-plan.json").is_file())
NORMAL = HERE.parent/"normal-native-92d3438f4/main.json.gz"
PIN = "d11194a45377c8ad22f607ec3401e7c16eb21619"
CASES = runpy.run_path(str(HERE/"cases.py"))
PROOFS = ["StorageLaw","DefaultStorage","StorageBacking"]
FACETS = [".olean",".olean.private",".olean.server",".ir"]

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def replay(sdk,donor,include_alternatives=False):
    sdk,donor=sdk.resolve(),donor.resolve()
    assert digest(NORMAL)=="7287c130ca8e8ab5e591395faa98242dffb566893d881432fec750123dfb0982"
    normal=json.loads(gzip.decompress(NORMAL.read_bytes()))
    assert digest(sdk/"lean")==normal["sdk"]["lean"]
    affected={"Patchelf.CLI.Flags"}
    graph=normal["modules"]
    for _ in graph:
        affected.update(n for n,m in graph.items() if affected.intersection(m["direct"]))
    assert affected=={"Patchelf.CLI.Flags","Patchelf.Main"}
    with tempfile.TemporaryDirectory(prefix="elf-dynamic-storage-") as tmp:
        root=Path(tmp)
        stage=root/"lib"
        cases=root/"cases"
        cases.mkdir()
        env=os.environ|{"LEAN_PATH":str(stage),"PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
        def run(cmd):
            return subprocess.check_output(cmd,env=env,cwd=stage,text=True)
        def facets(f):
            return {x:digest(f.with_suffix(x)) for x in FACETS if f.with_suffix(x).is_file()}
        for name,entry in graph.items():
            rel=Path(*name.split(".")).with_suffix(".lean")
            src=donor/rel
            assert digest(src)==entry["sourceSHA"] and facets(src)==entry["facets"],name
            dst=stage/rel
            dst.parent.mkdir(parents=True,exist_ok=True)
            if name in affected:
                dst.write_bytes(subprocess.check_output(["git","-C",REPO,"show",PIN+":lean/"+str(rel)]))
            else:
                for suffix in [".lean",*entry["facets"]]:
                    before,after=src.with_suffix(suffix),dst.with_suffix(suffix)
                    if before.stat().st_dev==dst.parent.stat().st_dev:os.link(before,after)
                    else:shutil.copyfile(before,after)
        (root/"version").write_bytes(subprocess.check_output(["git","-C",REPO,"show",PIN+":version"]))
        for n in PROOFS:shutil.copyfile(HERE/(n+".lean"),stage/(n+".lean"))
        modules={}
        for name in ["Patchelf.CLI.Flags","Patchelf.Main",*PROOFS]:
            rel=Path(*name.split(".")).with_suffix(".lean")
            src=stage/rel
            run([sdk/"lean","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel])
            deps=[]
            for file in map(Path,run([sdk/"lean","--deps",rel]).splitlines()):
                if file.is_relative_to(stage):deps.append(".".join(file.relative_to(stage).with_suffix("").parts))
                else:assert file.is_relative_to(sdk.parent/"lib/lean")
            if name in affected:assert sorted(set(deps))==sorted(graph[name]["direct"])
            modules[name]={"sourceSHA":digest(src),"facets":facets(src),"direct":deps,"lines":len(src.read_bytes().splitlines())}
        for name in ["Patchelf.CLI.Flags","Patchelf.Main",*PROOFS]:run([sdk/"leanchecker",name])
        audit=(HERE/"Audit.lean").read_text()
        (stage/"Audit.lean").write_text(audit)
        declarations=run([sdk/"lean","-DwarningAsError=true","Audit.lean"]).strip()
        seeds=CASES["make"](cases)
        baseline=CASES["cli"](cases,sdk,donor,seeds)
        candidate=CASES["cli"](cases,sdk,stage,seeds)
        observations=CASES["probes"](cases,sdk,stage)
        assert CASES["representation"](cases,sdk,stage)==json.loads((HERE/"representation.json").read_text())
        if include_alternatives:
            compare=runpy.run_path(str(HERE/"alternatives.py"))["compare"]
            assert compare(sdk,stage)==json.loads((HERE/"contrasts.json").read_text())
        return {"product":PIN,"parent":"03b09da906d44a3eadba7d2dd90a16b68e1f7c63",
                "normalAuthority":digest(NORMAL),"lean":digest(sdk/"lean"),"changed":modules,
                "audit":declarations,"selected":baseline,"candidate":candidate,"controls":observations}

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sdk",required=True,type=Path)
    ap.add_argument("--lib",required=True,type=Path,help="combined native parent source and four facets")
    ap.add_argument("--save",type=Path,help="write the observed receipt here")
    ap.add_argument("--alternatives",action="store_true",help="also reconstruct the spatial-only and unrounded experiments")
    args=ap.parse_args()
    result=replay(args.sdk,args.lib,args.alternatives)
    if args.save:args.save.write_bytes(gzip.compress(json.dumps(result,sort_keys=True,separators=(",",":")).encode(),mtime=0))
    else:assert result==json.loads(gzip.decompress((HERE/"results.json.gz").read_bytes()))
    print("Authenticated normal ancestry, complete affected VM closure, five kernels, axiom audit, source pairs and process controls passed.")
