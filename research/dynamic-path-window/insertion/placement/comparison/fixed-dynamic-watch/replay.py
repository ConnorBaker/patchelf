"""Check fixed-root realizations, section/byte watch distinctions and actual native calls."""
import argparse
import ast
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from sections import geometry
import sys

parser=argparse.ArgumentParser(description=__doc__)
for field in ("worlds","selected","lake","mathlib","fixed-imports","watch-imports","out"):
    parser.add_argument("--"+field,type=Path,required=True)
parser.add_argument("--cc",default="cc")
args=parser.parse_args()
root=args.out.resolve()
root.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
registered=here.parents[4]/"production-cli-parity/runpath-runtime-refinement/RegisteredReads.lean"
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def lean(script,imports,*argv):
    return subprocess.run([args.lake.resolve(),"env","lean","-DwarningAsError=true","--run",script,*argv],
                          cwd=args.mathlib.resolve(),env=dict(os.environ,LEAN_PATH=str(imports.resolve())),
                          text=True,capture_output=True,check=True).stdout
def basename(text):
    return re.sub(r'"[^"]*/([^"/]+)"',r'"\1"',text)

evidence={"fixed":{},"jmprel":{}}
subprocess.run([args.cc,"-shared","-fPIC",here/"debug-observer.c","-o",root/"observe.so","-ldl"],check=True)
for mode in ("now","lazy"):
    world=(args.worlds/mode).resolve()
    inp=world/"source"; witness=world/"middle"; selected=(args.selected/(mode+"-jmprel-output")).resolve()
    kinds=["debug","count"] + (["flags","share","split","trailing"] if mode=="now" else [])
    targets=[]
    for kind in kinds:
        out=root/(mode+"-"+kind)
        subprocess.run([sys.executable,here/"fixed.py",inp,witness,kind,out],check=True)
        targets.append(out)
    terminal=ast.literal_eval(lean(here/"FixedSourceRead.lean",args.fixed_imports,inp).strip())
    original=[inp,*targets]
    certified=basename(lean(here/"Cert.lean",args.fixed_imports,*original))
    ss=[json.loads(line) for line in lean(registered,args.fixed_imports,*original).splitlines()]
    registered_values={Path(o["file"]).name:o["reads"] for o in ss}
    native={}
    for path in original:
        samples=[]
        for eager in (False,True):
            env=dict(os.environ,LD_LIBRARY_PATH=str(world/"lib"),LD_PRELOAD=str(root/"observe.so"))
            if eager:env["LD_BIND_NOW"]="1"
            res=subprocess.run([path],env=env,capture_output=True,text=True)
            assert res.returncode==22
            samples.append([res.returncode,res.stdout.strip()])
        native[path.name]=samples
    item={"terminal":list(terminal),"input":digest(inp),"pool_rehome_witness":digest(witness),"output":{p.name:digest(p) for p in targets},
          "strictCertifier":certified,"actualReads":registered_values,"native":native}
    if mode=="now":
        item["sectionGeometry"]={p.name:geometry(p) for p in original}
        probes=[]
        for kind in ("share","split"):
            mid=root/(mode+"-"+kind);out=root/(kind+"-removed")
            lean(here/"Remove.lean",args.fixed_imports,mid,out);out.chmod(0o755)
            env=dict(os.environ,LD_LIBRARY_PATH=str(world/"lib"))
            assert subprocess.run([out],env=env).returncode==22
            probes.extend((mid,out))
        item["coordinates"]=basename(lean(here/"Coordinate.lean",args.fixed_imports,inp,*probes))
        item["removed"]={p.name:digest(p) for p in probes[1::2]}
    else:
        fail=subprocess.run([sys.executable,here/"fixed.py",inp,witness,"share",root/"lazy-share"],
                            capture_output=True,text=True)
        assert fail.returncode!=0 and "DT_NULL would overwrite watched GOT" in fail.stderr
    evidence["fixed"][mode]=item
    observed=lean(here/"JmprelRead.lean",args.watch_imports,inp,selected)
    rows=ast.literal_eval("["+re.sub(r'\)\s*\(', "),(",observed.strip())+"]")
    assert rows[0][1:]==rows[1][1:] and rows[0][2:5]==(144,1024,144)
    evidence["jmprel"][mode]={"target":digest(selected),"address":rows[0][1],"roleWidth":rows[0][2],
                              "sectionWidth":rows[0][3],"watched":rows[0][5]}
world=(args.worlds/"now").resolve()
subprocess.run([sys.executable,here/"watch-controls.py",world/"source",root],check=True)
fs=[root/("watch-"+k) for k in ("interior","typed","short","duplicate","zero")]
evidence["watchControls"]=basename(lean(here/"WatchDistinctions.lean",args.watch_imports,world/"source",*fs))
for f in fs[:-1]:
    assert subprocess.run([f],env=dict(os.environ,LD_LIBRARY_PATH=str(world/"lib"))).returncode==22
(root/"observed.json").write_text(json.dumps(evidence,indent=2)+"\n")
baseline=here/"results.json.gz"
if baseline.exists() and json.loads(gzip.decompress(baseline.read_bytes()))!=evidence:
    raise SystemExit("actual recorded values differ")
print("eight fixed-root alternatives, two set/remove chains, two actual selected targets and five selector ablations")
