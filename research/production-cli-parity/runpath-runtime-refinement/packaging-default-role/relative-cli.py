"""Exercise the positional request and its optional spelling from a real relative working directory."""
import argparse,hashlib,json,os,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ("lake","mathlib","build","apt-case","out"):
    p.add_argument("--"+name,type=Path,required=True)
a=p.parse_args()
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
sha=lambda data:hashlib.sha256(data).hexdigest()
src=out/"--runtime-relocations"
shutil.copyfile(a.apt_case/"source",src)
before=sha(src.read_bytes())
records=[]
for cover in ([],["--runtime-relocations"]):
    prefix="flag" if cover else "normal"
    middle=prefix+" intermediate file"; final=prefix+" final file"
    argv=[*cover,src.name,"$ORIGIN/lib",middle,final]
    lean=a.lake.resolve().with_name("lean")
    cmd=[a.lake.resolve(),"env","sh","-c",'cd "$1" && shift && exec "$@"',"shell",out,lean,"--run",
         a.build.resolve()/"source/PackagingAppendMain.lean",*argv]
    env={k:os.environ[k] for k in ("HOME","PATH","LANG","LC_ALL","TMPDIR") if k in os.environ}
    env["LEAN_PATH"]=str((a.build/"imports").resolve())
    res=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True,check=True,timeout=180)
    assert (out/middle).read_bytes()==(a.apt_case/"middle").read_bytes()
    assert (out/final).read_bytes()==(a.apt_case/"removed").read_bytes()
    assert sha(src.read_bytes())==before
    records.append(dict(argv=argv,policy=res.stdout.strip(),source=before,middle=sha((out/middle).read_bytes()),output=sha((out/final).read_bytes())))
print(json.dumps(records,indent=2))
