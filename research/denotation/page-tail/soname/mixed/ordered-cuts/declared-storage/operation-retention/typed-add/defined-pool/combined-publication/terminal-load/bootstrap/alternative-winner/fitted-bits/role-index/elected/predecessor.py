"""Use only a checked 6b72ff131 VM prefix. Recompile the single isolated leaf and its probe."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path
from replay import HERE, SYMBOLS, blob, fixtures, sha


def run(repo, sdk, lib, w):
    fixtures(repo,w)
    env=os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
    def execute(args, root):
        return subprocess.run(args,env=env | {"LEAN_PATH":str(root)},cwd=w,capture_output=True,text=True)
    root=w/"lib"
    root.mkdir()
    name=Path("Patchelf/Elf/MappedPathSet")
    for f in lib.rglob("*"):
        if f.is_file() and f.name.split(".")[0]!="MappedPathSet":
            dest=root/f.relative_to(lib)
            dest.parent.mkdir(parents=True,exist_ok=True)
            try: os.link(f.resolve(),dest)
            except OSError: shutil.copyfile(f,dest)
    original = blob(repo,f"{SYMBOLS}:lean/{name}.lean")
    old=b"p == area && r.pool[index-1]? == some 0 &&"
    assert original.count(old)==1
    src=w/name.with_suffix(".lean")
    src.parent.mkdir(parents=True,exist_ok=True)
    src.write_bytes(original.replace(old,b"p == area &&"))
    out=root/name.with_suffix(".olean")
    build=execute([sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",out,src.relative_to(w)],root)
    assert build.returncode==0,(build.stdout,build.stderr)
    kernel=execute([sdk/"leanchecker","Patchelf.Elf.MappedPathSet"],root)
    assert kernel.returncode==0,(kernel.stdout,kernel.stderr)
    rows=[]
    for role,tier in [("before",lib),("after",root)]:
        for n in ["inner-clear","inner-symbol","nested-clear","nested-symbol"]:
            r=execute([sdk/"lean","--run",HERE/"Predecessor.lean",n],tier)
            rows.append([role,n,sha((w/n).read_bytes()),r.returncode,r.stdout.strip(),r.stderr.strip()])
    return {"product":SYMBOLS,"beforeSource":sha(original),"afterSource":sha(src.read_bytes()),
        "beforeFacet":sha((lib/name.with_suffix(".olean")).read_bytes()),"afterFacet":sha(out.read_bytes()),
        "lines":[len(original.splitlines()),len(src.read_bytes().splitlines())],"cases":rows}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for a in ["repo","sdk","lib"]:
        p.add_argument(a,type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-previous-nul-") as t:
        result=run(a.repo.resolve(),a.sdk.resolve(),a.lib.resolve(),Path(t))
    print(json.dumps(result,indent=2,sort_keys=True))
