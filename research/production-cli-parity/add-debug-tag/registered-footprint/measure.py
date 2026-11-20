"""Compare a checked source reader with the unguarded editor on disjoint files."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile

p=argparse.ArgumentParser()
for opt in ("lean","imports","writer","guest","sysroot","work"):
    p.add_argument("--"+opt,required=True)
args=p.parse_args()
d=Path(args.work).resolve()
d.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
cases=json.loads((here/"fixtures.json").read_text())
def sha(b): return hashlib.sha256(b).hexdigest()
blobs=d/"fixtures"
blobs.mkdir()
with tarfile.open(here/"fixtures.tar.gz","r:gz") as archive:
    for entry in archive:
        assert entry.isfile()
        content=archive.extractfile(entry).read()
        assert entry.name==sha(content)
        (blobs/entry.name).write_bytes(content)
suite={k:str(blobs/c["source"]) for k,c in cases.items()}
original={k:sha(Path(f).read_bytes()) for k,f in suite.items()}
driver='''import FootprintCommand
open Patchelf.Elf.ClassView.DebugTag
def measureOne (key : String) (f dest : System.FilePath) : IO Unit := do
  let src ← IO.FS.readBinFile f
  match guarded src with
  | .error why => IO.println (repr (key,why))
  | .ok out => IO.FS.writeBinFile dest out.bytes
'''
for key,path in suite.items():
    wd=d/key
    wd.mkdir(parents=True)
    driver+=f'#eval measureOne {json.dumps(key)} {json.dumps(str(Path(path).resolve()))} {json.dumps(str(wd/"result"))}\n'
(d/"Cases.lean").write_text(driver)
r=subprocess.run([args.lean,"-j1","-DmaxHeartbeats=200000","-DwarningAsError=true",d/"Cases.lean"],
                 env=dict(os.environ,LEAN_PATH=args.imports),cwd=d,capture_output=True)
(d/"source-reader.log").write_bytes(r.stdout+r.stderr)
r.check_returncode()
def native(key,src,folder):
    case=cases[key]
    if case["role"]=="static": return None
    folder.mkdir()
    if case["role"]=="main":
        exe=folder/"executable"
        shutil.copyfile(src,exe)
        shutil.copyfile(blobs/case["companion"],folder/"libreader.so")
    else:
        exe=folder/"main"
        shutil.copyfile(src,folder/"libprobe.so")
        shutil.copyfile(blobs/case["companion"],exe)
    exe.chmod(0o755)
    r=subprocess.run([args.guest,"-L",args.sysroot,"-E","LD_LIBRARY_PATH="+str(folder),exe],
                     cwd=folder,capture_output=True,timeout=10)
    return dict(exit=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.decode(errors="replace").replace(str(folder),"<sandbox>"))
rows={}
for key,path in suite.items():
    f=Path(path).resolve();wd=d/key
    obj=wd/"result";raw=wd/"ordinary"
    cmd=subprocess.run([args.writer,"--add-debug-tag","--output",raw,f],capture_output=True)
    src=native(key,f,wd/"guest-source")
    if obj.exists(): assert cmd.returncode==0 and raw.read_bytes()==obj.read_bytes(),key
    assert sha(f.read_bytes())==original[key],key
    rows[key]=dict(source=original[key],admitted=obj.exists(),output=sha(obj.read_bytes()) if obj.exists() else None,
                   ordinary_exit=cmd.returncode,ordinary_output=sha(raw.read_bytes()) if raw.exists() else None,
                   guest=src,ordinary_guest=native(key,raw,wd/"guest-ordinary") if raw.exists() else None)
(d/"result.json").write_text(json.dumps(dict(writer=sha(Path(args.writer).read_bytes()),cases=rows),indent=2)+"\n")
