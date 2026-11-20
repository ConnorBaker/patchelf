"""Build the byte-indexed source from its sealed research parent and exercise native argv."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for arg in ["parent", "project", "sdk", "output", "true", "apt"]:
    parser.add_argument("--" + arg, required=True, type=Path)
a = parser.parse_args()
parent, project, sdk, output, true, apt = (p.resolve() for p in vars(a).values())
here = Path(__file__).resolve().parent
r = json.loads((here / "receipt.json").read_text())
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def require(value, message):
    if not value:
        raise ValueError(message)
output.mkdir(exist_ok=False)
src, obj = output / "src", output / "olean"
src.mkdir()
obj.mkdir()
artifacts = {"research":obj,"production":project/".lake/build/lib/lean",
             "Cli":project/".lake/packages/Cli/.lake/build/lib/lean","sdk":sdk/"lib/lean"}
env = {**os.environ,"LEAN_PATH":os.pathsep.join(map(str,list(artifacts.values())[:3]))}
lean = [sdk/"bin/lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-j1"]
cli = project/".lake/build/bin/patchelf"
require(sha(cli)==r["cli"],"different native executable")
for n, digest in r["parent_modules"].items():
    p = parent/"src"/(n+".lean")
    require(sha(p)==digest,n)
    shutil.copyfile(p,src/p.name)
require(sha(here/"byte-index.patch")==r["patch"],"research overlay differs")
subprocess.run(["patch","--silent","-p1","-i",here/"byte-index.patch"],cwd=src,check=True)
shutil.copyfile(here/"RawPool.lean",src/"RawPool.lean")
done = set()
def build(n):
    if n in done:
        return
    m = r["modules"][n]
    for dep in m["imports"]:
        group, name = dep.split(":",1)
        if group=="research":
            build(name.removesuffix(".olean"))
    f = src/(n+".lean")
    require(sha(f)==m["source"],n+" source differs")
    deps = subprocess.check_output([*lean,"--deps",f.name],cwd=src,env=env,text=True).splitlines()
    observed = {}
    for target in deps:
        path = Path(target).resolve()
        group,base=next((group,base) for group,base in artifacts.items() if path.is_relative_to(base))
        observed[group+":"+path.relative_to(base).as_posix()]=sha(path)
    require(observed==m["imports"],n+" imports differ")
    dest = obj/(n+".olean")
    if m["parent_reused"]:
        shutil.copyfile(parent/"olean"/dest.name,dest)
    else:
        subprocess.run([*lean,"-o",dest,f.name],env=env,cwd=src,check=True)
    require(sha(dest)==m["object"],n+" compiled object differs")
    if n=="LiteralDash":
        for name,digest in r["extra_facets"].items():
            shutil.copyfile(parent/"olean"/name,obj/name)
            require(sha(obj/name)==digest,name)
    done.add(n)
for name in r["modules"]:
    build(name)
control = src/"Controls.lean"
shutil.copyfile(here/"Controls.lean",control)
for label,source in [("true",true),("apt",apt)]:
    shutil.copyfile(source,src/(label+".source"))
checked=subprocess.check_output([*lean,control.name],env=env,cwd=src,text=True)
print(checked,end="")
rows=[]
for label,source in [("true",true),("apt",apt)]:
    for name,raw in [("invalid",b"z\xff"),("replacement","z�".encode()),("text",b"$ORIGIN/lib")]:
        dest=output/(label+"-"+name+".public")
        subprocess.run([cli,b"--set-rpath",raw,b"--output",dest,source],check=True)
        require(dest.read_bytes()==(src/(label+"-"+name+".cert")).read_bytes(),"emitted bytes differ")
        printed=subprocess.check_output([cli,b"--print-rpath",dest])
        require(printed==raw+b"\n","printed RUNPATH differs")
        rows.append(dict(source=sha(source),requested=raw.hex(),output=sha(dest),size=dest.stat().st_size))
print(json.dumps(rows,indent=2))
(output/"observations.json").write_text(json.dumps(rows,indent=2)+"\n")
# Counted response files can express a NUL, which literal POSIX argv cannot.
body=output/"counted"
body.write_bytes(b"z\0\xff")
dest=output/"counted.public"
subprocess.run([cli,"--set-rpath","@"+str(body),"--output",dest,true],check=True)
printed=subprocess.check_output([cli,"--print-rpath",dest])
require(printed==b"z\n" and (body.read_bytes()+b"\0") in dest.read_bytes(),"counted response differs")
response=dict(argument=body.read_bytes().hex(),printed=printed.hex(),output=sha(dest))
(output/"response.json").write_text(json.dumps(response,indent=2)+"\n")
