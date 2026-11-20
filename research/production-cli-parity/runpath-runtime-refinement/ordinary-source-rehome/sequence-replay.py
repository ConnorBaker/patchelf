"""Evaluate source admission, actual GNU/eager set and reopened removal on the same source/request controls."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess
P=pathlib.Path
p=argparse.ArgumentParser(description=__doc__)
for key in ("lake","mathlib","imports","sources","cases","out"):
    p.add_argument("--"+key,required=True,type=P)
a=p.parse_args()
base=P(__file__).resolve().parent
controls=json.loads((base/"source-control.json").read_text())
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(entry,*argv,refused=False):
    env={key:os.environ[key] for key in ("HOME","PATH","LANG","LC_ALL","TMPDIR") if key in os.environ}
    env["LEAN_PATH"]=str(a.imports.resolve())
    r=subprocess.run([a.lake.resolve(),"env","lean","-DwarningAsError=true","--run",
                      a.sources.resolve()/(entry+".lean"),*argv],env=env,cwd=a.mathlib,
                      capture_output=True,text=True)
    if refused:
        assert r.returncode!=0 and "mapped retained windows" in r.stderr,(r.stdout,r.stderr)
    else:
        assert r.returncode==0,(r.stdout,r.stderr)
    return (r.stdout+r.stderr).strip()
rows={}
for key, prior in controls.items():
    case=out/key
    case.mkdir()
    shutil.copytree(a.cases/key/"lib",case/"lib")
    source=case/"source"
    shutil.copy2(a.cases/key/"original",source)
    assert sha(source)==prior["files"][0]
    mid,end=case/"middle",case/"removed"
    opt=["jmprel",source,"$ORIGIN/lib"]
    ready=run("PolicyPackageReady",*opt)
    assert "watch="+key.split("-")[1]+",144" in ready and not mid.exists() and not end.exists()
    run("PolicyPackageMain",*opt,mid,end)
    ids=[sha(file) for file in (source,mid,end)]
    assert ids==prior["files"] and sha(case/"lib/libboth.so")==prior["provider"]
    rejected=[]
    if key.endswith("-2072"):
        sentinel=b"existing unrelated contents\n"
        for file in (mid,end):
            file.write_bytes(sentinel)
        rejected.append(run("PolicyPackageReady","adjacent",source,"$ORIGIN/lib",refused=True))
        rejected.append(run("PolicyPackageMain","adjacent",source,"$ORIGIN/lib",mid,end,refused=True))
        assert mid.read_bytes()==end.read_bytes()==sentinel
    rows[key]=dict(ready=ready,files=ids,rejected=rejected,sameBytesAsNativeAndSixObservationControl=True)
print(json.dumps(rows,indent=2))
