"""Replay actual production readers, finite source licensing and i386 package lookup."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
for key in ("out", "lean", "old-imports", "new-imports", "qemu", "sysroot", "patchelf"):
    parser.add_argument("--"+key, type=Path, required=True)
args = parser.parse_args()
folder=args.out.resolve()
folder.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
for name in ("shadow","a","b"):
    path=folder/name
    if name!="shadow":
        path.mkdir()
        path=path/"libchoice.so"
    path.write_bytes(gzip.decompress((here/"inputs"/(name+".gz")).read_bytes()))
subprocess.run([sys.executable,here/"make.py",folder/"shadow",folder],check=True)
def run(cmd, env=None):
    return subprocess.run(cmd,cwd=folder,env=env,text=True,capture_output=True,timeout=120)
def lean(script,imports,*argv):
    return run([args.lean.resolve(),"-DwarningAsError=true","--run",here/script,*argv],
               dict(os.environ,LEAN_PATH=str(imports.resolve())))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
modes=["dyn-"+k for k in ("same","path","strtab","bad","null","later-null","repoint")]
report={"readers":{},"licensed":{},"production":{},"guest":{}}
for name,imports in [("old",args.old_imports),("new",args.new_imports)]:
    result=lean("DynRoots.lean",imports,*modes)
    assert result.returncode==0,result.stderr
    report["readers"][name]=result.stdout
for case in ["source","no-alias","suffix","only-linked-stored","dyn-same"]:
    result=lean("Shadow.lean",args.old_imports,case,case+".unsafe",case+".selected")
    assert (result.returncode!=0)==(case=="only-linked-stored"),(case,result.stdout,result.stderr)
    report["licensed"][case]=[result.returncode,result.stdout,result.stderr]
for case in ["source","no-alias","suffix","only-linked-stored",*modes[:-1]]:
    dst=folder/(case+".cli")
    result=run([args.patchelf.resolve(),"--set-rpath","$ORIGIN/b","--output",dst,folder/case])
    report["production"][case]=[result.returncode,result.stderr,sha(dst) if dst.exists() else None]
assert (folder/"source.selected").read_bytes()==(folder/"repoint").read_bytes()
assert (folder/"dyn-same.selected").read_bytes()==(folder/"dyn-repoint").read_bytes()
for case in ["source","section-only","mirror","repoint","no-alias.selected","suffix.selected",*modes]:
    path=folder/case
    path.chmod(0o755)
    result=run([args.qemu.resolve(),"-L",args.sysroot.resolve(),path],{"LANG":"C","PATH":"/usr/bin:/bin"})
    report["guest"][case]=result.returncode
data=json.dumps(report,indent=2)+"\n"
(folder/"observed.json").write_text(data)
baseline=here/"observed.json.gz"
if baseline.exists():
    assert json.loads(gzip.decompress(baseline.read_bytes()))==report
print("Finite source licenses, ten public requests, two runtime readers and thirteen i386 executions checked.")
