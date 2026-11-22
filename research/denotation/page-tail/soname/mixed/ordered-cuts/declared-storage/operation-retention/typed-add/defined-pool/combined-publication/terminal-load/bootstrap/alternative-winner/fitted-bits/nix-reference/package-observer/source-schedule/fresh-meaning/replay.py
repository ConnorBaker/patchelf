"""Build the exact source-indexed mapped-role proof, or its projected-read comparator."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
PACKAGE = PARENT.parent
REPO = next(d for d in HERE.parents if d.name == "research").parent
RECORD = json.load(gzip.open(HERE/"bindings.json.gz"))
BASE = json.load(gzip.open(PACKAGE.parents[1]/"ordinary-source/parent-vm.json.gz"))
BUILD = json.loads((PARENT/"verified.json").read_text())["build"]
BOOT = json.load(gzip.open(next(d for d in HERE.parents if d.name=="bootstrap")/"bindings.json.gz"))

def digest(b):
    return hashlib.sha256(b).hexdigest()

def source(name):
    r = RECORD["modules"][name]
    def git(ref):
        return sp.check_output(["git","-C",REPO,"show",ref])
    if "file" in r:
        data=(HERE/r["file"]).read_bytes()
    elif "counts" in r:
        data=(HERE/"counts"/(name+".lean")).read_bytes().replace(b"OrdinaryNames.demand",b"StoredSections.demand")
    elif "preparation" in r:
        data=runpy.run_path(str(PARENT/"stored-preparation/replay.py"))["source"](name).encode()
    elif "checkout" in r:
        data=(REPO/r["checkout"]).read_bytes()
    elif "git" in r:
        data=git(r["git"])
    elif "generated" in r:
        data=r["generated"].encode()
    else:
        before=(REPO/r["baseCheckout"]).read_bytes() if "baseCheckout" in r else git(r["base"])
        with TemporaryDirectory(prefix="role-source-") as d:
            p=Path(d)/"base";p.write_bytes(before)
            sp.run(["patch","-s",p],input=r["patch"].encode(),check=True)
            data=p.read_bytes()
    assert digest(data)==r["source"],name
    return data

def prepare(work,sdk,base,warm=False,roots=("ActualMapped",)):
    """Return one flat verified import directory. --warm accepts the 4ccd product; default expects 15113183."""
    work,sdk,base=map(lambda p:Path(p).resolve(),(work,sdk,base))
    work.mkdir(parents=True,exist_ok=True)
    assert digest((sdk/"lean").read_bytes())==RECORD["sdk"]
    if not warm:
        original=work/"rebind";original.mkdir()
        base,_,observed=runpy.run_path(str(PARENT/"replay.py"))["graph"](original,base,sdk/"lean")
        assert observed==BUILD
    upper=work/"lib";upper.mkdir()
    env=os.environ|{"LEAN_PATH":str(upper),"PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
    def command(*xs):
        p=sp.run(xs,cwd=upper,env=env,capture_output=True,text=True)
        if p.returncode:
            raise RuntimeError((xs,p.stdout,p.stderr))
        return p.stdout
    for n,facets in BASE["facets"].items():
        rel=n.replace(".","/")
        use=BUILD["recompiled"].get(n,{}).get("facets",facets)
        for ext,h in use.items():
            src=(base/(rel+ext)).resolve(strict=True)
            assert digest(src.read_bytes())==h,(n,ext)
            dst=upper/(rel+ext);dst.parent.mkdir(parents=True,exist_ok=True)
            try:os.link(src,dst)
            except OSError:shutil.copyfile(src,dst)
    nodes=RECORD["modules"];done=set(BASE["facets"])
    def compile(n):
        if n in done:return
        r=nodes[n]
        for dep in r["direct"]:compile(dep)
        rel=n.replace(".","/");p=upper/(rel+".lean");p.parent.mkdir(exist_ok=True,parents=True)
        p.write_bytes(source(n))
        edges=sorted({'.'.join(Path(d).relative_to(upper).with_suffix('').parts) for d in
                      command(sdk/"lean","--deps",rel+".lean").splitlines() if Path(d).is_relative_to(upper)})
        assert edges==r["direct"],(n,edges,r["direct"])
        if r["facets"]:
            command(sdk/"lean","-DwarningAsError=true","-o",rel+".olean",rel+".lean")
            for ext,h in r["facets"].items():assert digest((upper/(rel+ext)).read_bytes())==h,(n,ext)
        done.add(n)
    for n in roots:compile(n)
    return upper

def controls(work,sdk,upper,driver="MappedCases"):
    r=runpy.run_path(str(PARENT/"returned-file/replay.py"))
    r["cases"](work)
    sp.run(["python3",PACKAGE.parent/"make.py",work],cwd=REPO,check=True)
    expected=json.loads((HERE/"controls.json").read_text())
    key=r["overlap"].KEY
    out=work/"outputs";out.mkdir(exist_ok=True)
    result={}
    for kind,source_hash in expected["originals"].items():
        source_file=work/(kind+".so");src=source_file.read_bytes()
        assert digest(src)==source_hash
        for mask in (0,191):
            args=[str(source_file),"$ORIGIN/new",key.decode(),str(src.index(key)),str(mask)]
            env=os.environ|{"PATH_ROLE_OUTPUTS":str(out),"LEAN_PATH":str(upper),"ROLE_CASE":"|".join(args)}
            cmd=[sdk/"lean","-DwarningAsError=true","-s","131072"]
            cmd+=[upper/(driver+".lean")] if driver=="MappedCases" else ["--run",upper/(driver+".lean"),*args]
            res=sp.run(cmd,cwd=upper,env=env,text=True,capture_output=True)
            assert res.returncode==0,(res.stdout,res.stderr)
            case=f"{kind}-{mask}";result[case]=clean(res.stdout)
            assert result[case]==expected[driver][case],(case,result[case],expected[driver][case])
        assert digest(source_file.read_bytes())==source_hash
    assert {p.name:digest(p.read_bytes()) for p in out.iterdir()}==expected["outputs"]
    return result

def clean(s):
    return [re.sub(r" (ms|ns)=[0-9]+","",ln) for ln in s.splitlines() if ln.strip()]

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path,help="Lean 4.29.1 SDK bin directory")
    parser.add_argument("base",type=Path,help="verified original 15113183 flat VM or --warm 4ccd VM")
    parser.add_argument("--warm",action="store_true")
    parser.add_argument("--comparator",action="store_true")
    args=parser.parse_args()
    sdk=args.sdk.resolve()
    with TemporaryDirectory(prefix="stored-mapped-") as d:
        w=Path(d);owner="FixedMeaning" if args.comparator else "ActualMapped"
        driver="Cases" if args.comparator else "MappedCases"
        upper=prepare(w,sdk,args.base,args.warm,[owner,driver])
        sp.run([sdk/"leanchecker","--fresh",owner],cwd=upper,env=os.environ|{"LEAN_PATH":str(upper),"PATH":str(sdk)+os.pathsep+os.environ["PATH"]},check=True)
        controls(w,sdk,upper,driver)
        print(owner,RECORD["roots"][owner],"; 17 source schedules / 14 emitted files; originals unchanged")
