"""Recompile the full research closure on a separately authenticated native prefix."""
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REQUEST = "$ORIGIN/../lib/long-directory-name"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(donor, sdk, work):
    ledger = json.loads(gzip.decompress((HERE / "bindings.json.gz").read_bytes()))
    normal_path = HERE.parent / "normal-native-d11194a45/main.json.gz"
    assert digest(normal_path) == ledger["normal"]
    normal = json.loads(gzip.decompress(normal_path.read_bytes()))
    assert digest(sdk / "lean") == normal["sdk"]["lean"]
    graph = ledger["modules"]
    fresh = work / "checked"
    fresh.mkdir()
    native = donor / "native"
    env = dict(os.environ, LEAN_PATH=str(fresh), PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    def invoke(*args, cwd=fresh):
        process = subprocess.run(args,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if process.returncode:
            raise RuntimeError(f"{args}: {process.stdout}")
        return process.stdout.strip()
    def relative(name):
        return Path(*name.split(".")).with_suffix(".lean")
    def locate(name):
        return next(d/relative(name) for d in [donor/"sealed",donor/"unforced",native] if (d/relative(name)).exists())
    for name, m in graph.items():
        f=locate(name)
        assert digest(f)==m["source"],name
        if name in normal["modules"]:
            p=normal["modules"][name]
            assert f.is_relative_to(native) and m["source"]==p["sourceSHA"]
            assert sorted(set(p["direct"]))==m["direct"]
            assert m["facets"]==p["facets"]
            dest=fresh/relative(name)
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.symlink_to(f)
            for suffix, sha in p["facets"].items():
                facet=f.with_suffix(suffix)
                assert digest(facet)==sha,(name,suffix)
                dest.with_suffix(suffix).symlink_to(facet)
        else:
            dest=fresh/relative(name)
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(f,dest)
    def build(name):
        rel=relative(name)
        lines=invoke(sdk/"lean","--deps",rel).splitlines()
        seen=set()
        for line in lines:
            path=Path(line)
            parent=next((d for d in (fresh,native) if path.is_relative_to(d)),None)
            if parent is None:
                assert path.is_relative_to(sdk.parent/"lib/lean"),line
            else:
                seen.add(".".join(path.relative_to(parent).with_suffix("").parts))
        assert sorted(seen)==graph[name]["direct"],(name,seen,graph[name]["direct"])
        invoke(sdk/"lean","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel)
        assert digest((fresh/rel).with_suffix(".olean"))==graph[name]["facets"][".olean"],name
    already=set(normal["modules"]) & set(graph)
    pending=set(graph)-already
    count=len(pending)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
        while pending:
            ready=sorted(n for n in pending if set(graph[n]["direct"])<=already)
            assert ready
            list(ex.map(build,ready))
            already.update(ready)
            pending.difference_update(ready)
    for root in ["Prepared","PublicMain"]:
        invoke(sdk/"leanchecker",root)
    cases={}
    for name in ["width40-","width41-","width96-","width96-160-200","width96-zero-hole","tail-160-1","tail-239-2","peer-null","peer-null-mark"]:
        file=donor/"cases"/name
        out=work/name
        p=subprocess.run([sdk/"lean","--run","PreparedCase.lean",file,REQUEST,out],
                         cwd=fresh,env=env,capture_output=True,text=True)
        ok=name not in {"tail-239-2","peer-null-mark"}
        assert (p.returncode==0)==ok and out.exists()==ok,(name,p.stderr)
        row={"input":digest(file),"result":(p.stdout+p.stderr).strip()}
        if ok:
            row["output"]=digest(out)
            ref=file.with_suffix(".candidate")
            if ref.is_file():
                assert out.read_bytes()==ref.read_bytes()
        cases[name]=row
    return {"sdk":normal["sdk"]["version"],"normal":ledger["normal"],"ledger":digest(HERE/"bindings.json.gz"),
            "recompiled":count,"nativeChecked":len(graph)-count,"totals":ledger["roots"],
            "kernel":["Prepared","PublicMain"],"cases":cases}

if __name__=="__main__":
    donor,sdk=map(lambda s:Path(s).resolve(),sys.argv[1:])
    with tempfile.TemporaryDirectory(prefix="patchelf-d111-proof-") as tmp:
        print(json.dumps(verify(donor,sdk,Path(tmp)),indent=2))
