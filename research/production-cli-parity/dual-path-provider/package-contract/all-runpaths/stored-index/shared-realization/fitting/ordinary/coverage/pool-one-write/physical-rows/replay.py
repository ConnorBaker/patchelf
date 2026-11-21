"""Rebuild the four singleton-field modules and check their source and compiler-resolved imports."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))
def cost(graph,root):
    seen=set()
    def visit(n):
        if n not in seen:
            seen.add(n)
            for m in graph[n]["direct"]: visit(m)
    visit(root)
    return {"modules":len(seen),"physical":sum(graph[n]["physical"] for n in seen),
            "directImports":sum(len(set(graph[n]["direct"])) for n in seen)}
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for f in ["sdk","upper","lower","report"]: p.add_argument("--"+f,required=True,type=Path)
    a=p.parse_args()
    sdk,upper,lower,report=map(Path.resolve,[a.sdk,a.upper,a.lower,a.report])
    repo=Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=HERE,text=True).strip())
    expected=read(HERE.parent/"lean/bindings.json.gz")
    old=repo/"research/production-cli-parity/mips-runtime-debug/active-debug-add/adjacent/traversal/ScalarOnly.lean"
    with tempfile.TemporaryDirectory(prefix="single-physical-rows-") as tmp:
        w=Path(tmp)
        env=os.environ|{"LEAN_PATH":os.pathsep.join(map(str,[w,upper,lower])),
                        "PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
        def call(*cmd):
            r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
            if r.returncode: raise ValueError((cmd,r.stdout,r.stderr))
            return r.stdout.strip()
        assert "f72c35b3f637c8c6571d353742168ab66cc22c00" in call(sdk/"lean","--version")
        shutil.copyfile(old,w/"ScalarOnly.lean")
        generator=runpy.run_path(str(HERE.parents[1]/"pool-source/index/schedule.py"))
        historical=call("git","-C",repo,"cat-file","blob","c5d65fe974c413dff2176c2a0e26b1be07b16b23")
        (w/"ScalarWord.lean").write_text(generator["scalar"](historical+"\n"))
        for n in ["PhysicalRows","CasesPhysical","RowsAudit"]:
            shutil.copyfile(HERE/(n+".lean"),w/(n+".lean"))
        new=["ScalarOnly","ScalarWord","PhysicalRows","CasesPhysical"]
        for n in new:
            call(sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean")
        graph={}
        def record(n,root):
            if n in graph: return
            rel=Path(*n.split("."))
            base=root/rel
            f=base.with_suffix(".lean")
            if not f.is_file() and (root.parents[3]/(str(rel)+".lean")).is_file():
                f=root.parents[3]/(str(rel)+".lean")
            deps={}
            for line in call(sdk/"lean","--deps",f).splitlines():
                d=Path(line);parent=max((r for r in [w,upper,lower] if d.is_relative_to(r)),
                                   key=lambda r: len(r.parts),default=None)
                if parent is None: assert d.resolve().is_relative_to(sdk.parent/"lib/lean");continue
                name=".".join(d.relative_to(parent).with_suffix("").parts)
                record(name,parent)
                assert graph[name]["facets"][".olean"]==sha(d),(n,name)
                deps[name]=sha(d)
            facets={e:sha(base.with_suffix(e)) for e in [".olean",".olean.private",".olean.server",".ir"]
                    if base.with_suffix(e).is_file()}
            if n not in new:
                ref=expected[n]
                assert ref["sourceSHA"]==sha(f) and ref["facets"]==facets and set(ref["direct"])==set(deps),n
            graph[n]={"source":sha(f),"facets":facets,"direct":deps,"physical":len(f.read_bytes().splitlines())}
        record("CasesPhysical",w)
        call(sdk/"leanchecker","--fresh","CasesPhysical")
        audit=call(sdk/"lean","-DwarningAsError=true","RowsAudit.lean")
        fixtures=dict(runpy.run_path(str(HERE.parent/"check.py"))["cases"]())
        zstd=bytearray(fixtures["zstd"])
        assert struct.unpack_from("<QQ",zstd,1045664)==(0,0)
        struct.pack_into("<Q",zstd,1045672,0xfeedface)
        fixtures["nonzero"]=zstd
        cases={}
        for name in ["zstd","z","dup","nonzero"]:
            f=w/name;f.write_bytes(fixtures[name])
            r=subprocess.run([sdk/"lean","--run","CasesPhysical.lean",f],cwd=w,env=env,text=True,capture_output=True)
            assert (r.returncode==1 and "stable row ordinals" in r.stderr) if name=="dup" else r.returncode==0,(name,r.stderr)
            assert "actualDecoderMatches=true" in r.stdout
            cases[name]={"inputSHA256":sha(f),"returncode":r.returncode,"stdout":r.stdout.strip(),"stderr":r.stderr.strip()}
        report.mkdir(parents=True,exist_ok=True)
        result={"bindings":graph,"cost":{n:cost(graph,n) for n in ["SingleSource","PhysicalRows","CasesPhysical"]},
                "axioms":audit,"kernel":"leanchecker --fresh CasesPhysical","cases":cases}
        (report/"receipt.json.gz").write_bytes(gzip.compress(json.dumps(result,sort_keys=True).encode(),mtime=0))
        print(result["cost"],audit,flush=True)

if __name__=="__main__": main()
