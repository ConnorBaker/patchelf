"""Recompile changed source and all reverse clients, then run both ELF activations."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess
import tempfile
import zipfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
trial = "bafa3821644df1c6cd1da07ff66d306f6f7f9740"
fixtures = "b7cefc02889b667b55459756d845a821f7391ad1"
scalar = "research/production-cli-parity/foreign-official-mips-pages/residual-consumers/backing-insertion/source-geometry/Scalar.lean"
added = "Patchelf.Elf.EvacuatedPool"
proofs = ["Scalar", "EvacuationLaw", "OriginLaw", "SingleTail"]

def git(*args):
    return subprocess.check_output(["git", "-C", repo, *args])

def sha(data):
    return hashlib.sha256(data).hexdigest()

def module(name):
    return Path(*name.split("."))

def get(p, name, suffix):
    return (p/module(name)).with_suffix(suffix)

def file_case(w, cli, src, name, n, q, osenv):
    dest = w/(name+str(n))
    initial = src.read_bytes()
    cmd = [*cli,"--force-rpath","--set-rpath",q,"--output",str(dest),str(src)]
    run = subprocess.run(cmd, capture_output=True, env=osenv, cwd=w/"lib", timeout=90)
    assert src.read_bytes() == initial
    r = {"case":name, "requestBytes":n, "sourceSHA":sha(initial), "code":run.returncode}
    if name == "zip":
        assert run.returncode == 1 and not dest.exists()
        r["error"] = run.stderr.decode().strip()
        return r
    if run.returncode:
        raise RuntimeError(run.stderr.decode())
    data = dest.read_bytes()
    _, a, e = tables(initial)
    _, b, f = tables(data)
    actual = subprocess.check_output(["readelf","-Wd",dest],text=True)
    assert re.findall(r"\((RPATH|RUNPATH)\).*?\[(.*?)\]", actual) == [("RPATH",q)]
    assert re.findall(r"\(SONAME\).*?\[(.*?)\]", actual) == [("libsample.so" if name != "alias" else store)]
    assert a==b and data[e:len(initial)]==initial[e:] and data[f:]==initial[e:]
    marker = (store_hash if name!="base" else "/original/long").encode()
    assert data.count(marker) == (name=="alias")
    assert subprocess.run([*cli,"--print-rpath",str(dest)],cwd=w/"lib",env=osenv,check=True,capture_output=True).stdout.rstrip(b"\n")==q.encode()
    r.update(bytes=len(data), outputSHA=sha(data), oldMarkerCount=data.count(marker),
             oldBody=e, newBody=f, memoryBytes=b)
    return r

def tables(data):
    phoff,shoff=struct.unpack_from("<QQ",data,32)
    phent,phnum,shent,shnum=struct.unpack_from("<HHHH",data,54)
    ends=[64,phoff+phent*phnum,shoff+shent*shnum]
    loads=[]
    for i in range(phnum):
        typ,flags,off,va,pa,fs,ms,align=struct.unpack_from("<IIQQQQQQ",data,phoff+i*phent)
        if typ: ends.append(off+fs)
        if typ==1: loads.append((flags,ms))
    for i in range(shnum):
        _,k,_,_,o,n=struct.unpack_from("<IIQQQQ",data,shoff+i*shent)
        if k not in (0,8): ends.append(o+n)
    assert len(loads)==1 and loads[0][0]==5
    return shoff,loads[0][1],max(ends)

store_hash="0123456789abcdfghijklmnpqrsvwxyz"
store=f"/nix/store/{store_hash}-old/lib"

def exercise(w, sdk, env):
    for name in ("grow.py","probe.s","dynamic.ld"):
        (w/name).write_bytes(git("show",f"{fixtures}:lean/tests/fixtures/page-tail/{name}"))
    b=runpy.run_path(str(w/"grow.py"))
    for name,rpath,soname in [("base","/original/long","libsample.so"),("nix",store,"libsample.so"),("alias",store,store)]:
        (w/(name+".so")).write_bytes(b["build"](w,rpath,soname)[0])
    z=w/"zip.so"
    shutil.copy(w/"base.so",z)
    anchor=b"__ANCHOR_898d42__"
    with zipfile.ZipFile(z,"a") as a:
        a.comment=anchor
        info=zipfile.ZipInfo("__main__.py",(2026,1,1,0,0,0))
        a.writestr(info,b"import sys\na=open(sys.argv[0],'rb').read()\nprint('ARCHIVE',a[1500],a[2048],a.count(bytes.fromhex('"+anchor.hex().encode()+b"')))\n")
    cli=[sdk/"lean","--run","PrivateCLI.lean"]
    tasks=[(x,n,b["TEXT"] if n==34 else (b["TEXT"]*2 if n==68 else "a"*256))
           for x in ("base","nix","alias") for n in (34,68,256)]+[("zip",256,"a"*256)]
    with ThreadPoolExecutor(3) as pool:
        cases=list(pool.map(lambda c:file_case(w,cli,w/(c[0]+".so"),*c,env),tasks))
    archive={}
    for zone in ["plain","enrolled"]:
        dest=w/zone
        subprocess.run([sdk/"lean","--run","SingleCase.lean",z,"a"*256,zone,dest],cwd=w/"lib",env=env,check=True)
        archive[zone]=subprocess.check_output(["python3","-IS",dest],text=True).strip()
    archive["source"]=subprocess.check_output(["python3","-IS",z],text=True).strip()
    assert archive=={"plain":"ARCHIVE 97 53 1","enrolled":"ARCHIVE 0 53 1","source":"ARCHIVE 0 53 1"}
    files=[w/(x+str(n)) for (x,n,q) in tasks if x!="zip"]+[w/x for x in ["enrolled","plain","zip.so","base.so","nix.so","alias.so"]]
    activations=json.loads(subprocess.check_output(["python3",here.parent.parent/"activated/runtime.py",*files]))
    assert all(v==[53,0] for v in activations.values())
    return {"public":cases,"activation":activations,"archive":archive}

def replay(w, sdk, donor, ledger):
    lib=w/"lib";lib.mkdir()
    env=dict(os.environ, PATH=str(sdk)+":"+os.environ["PATH"], LEAN_PATH=str(lib))
    source=json.loads(gzip.decompress(ledger.read_bytes()))["modules"]
    edges={n:set(row["direct"]) for n,row in source.items()}
    changed=set()
    for n,row in source.items():
        src=get(lib,n,".lean");src.parent.mkdir(parents=True,exist_ok=True)
        for suffix,digest in {".lean":row["sourceSHA"],**row["facets"]}.items():
            inp=get(donor,n,suffix)
            assert sha(inp.read_bytes())==digest, inp
            dest=get(lib,n,suffix)
            try: os.link(inp.resolve(),dest)
            except OSError: shutil.copyfile(inp,dest)
        if n.startswith("Patchelf."):
            s=git("show",f"{trial}:lean/{module(n)}.lean")
            if sha(s)!=row["sourceSHA"]: src.unlink();src.write_bytes(s);changed.add(n)
    for patch in ["shared.patch","dispatch.patch"]:
        subprocess.run(["patch","-p2","--no-backup-if-mismatch","-i",str(here/patch)],cwd=lib,check=True,stdout=subprocess.DEVNULL)
    edges[added]={"Patchelf.Elf.MappedPathSet","Patchelf.Elf.Validate","Patchelf.Elf.ResolutionCacheIO","Patchelf.Elf.FileTrailer"}
    edges["Patchelf.CLI.Flags"].add(added)
    shutil.copyfile(here/"EvacuatedPool.lean",get(lib,added,".lean"))
    changed.add(added)
    for n,deps in {"Scalar":["Patchelf.Elf.ClassPlacement"],"OriginLaw":["Patchelf.Elf.ClassCacheNotes"],
                  "EvacuationLaw":["Scalar",added],"SingleTail":[added]}.items():
        edges[n]=set(deps);changed.add(n)
        get(lib,n,".lean").write_bytes(git("show",'896066e740fccd0e269081dcfc62009a79a73e3d:'+scalar) if n=="Scalar" else (here/(n+".lean")).read_bytes())
    for n in ["PrivateCLI","SingleCase"]:
        shutil.copyfile(here/(n+".lean"),lib/(n+".lean"))
    (w/"version").write_bytes(git("show",f"{trial}:version"))
    built=set();receipt={}
    def build(n):
        if n in built:return
        for d in sorted(edges[n]):build(d)
        src=get(lib,n,".lean")
        args=[sdk/"lean","-DwarningAsError=true"]
        actual=subprocess.check_output([*args,"--deps",src.relative_to(lib)],cwd=lib,env=env,text=True).splitlines()
        project={str(Path(f).relative_to(lib).with_suffix("")).replace("/",".") for f in actual if Path(f).is_relative_to(lib)}
        assert project==edges[n],(n,project^edges[n])
        if n in changed or edges[n]&changed:
            changed.add(n)
            for ext in [".olean",".ir",".olean.private",".olean.server"]: get(lib,n,ext).unlink(missing_ok=True)
            subprocess.run([*args,"-o",get(lib,n,".olean").relative_to(lib),src.relative_to(lib)],cwd=lib,env=env,check=True)
        data=src.read_bytes()
        receipt[n]={"source":sha(data),"physical":len(data.splitlines()),"imports":sorted(edges[n])}
        built.add(n)
    for root in ["Patchelf.Main",*proofs]:build(root)
    for name in ["OriginLaw","EvacuationLaw","Patchelf.Elf.EvacuatedPool"]:
        subprocess.run([sdk/"leanchecker",name],cwd=lib,env=env,check=True)
    return {"material":receipt, "reverse":sorted(changed), **exercise(w,sdk,env)}

if __name__=="__main__":
    arg=ArgumentParser()
    arg.add_argument("sdk",type=Path)
    arg.add_argument("flat_e464",type=Path)
    arg.add_argument("output",type=Path)
    args=arg.parse_args()
    [ledger]=repo.glob("research/**/product-e464-native/main.json.gz")
    assert sha(ledger.read_bytes())=="2d2d580b76e3ab84e406b845589fca58f917b30d47c82ae87a6ea4de8ed06522"
    assert sha((args.sdk/"lean").read_bytes())==json.loads(gzip.decompress(ledger.read_bytes()))["sdk"]["lean"]
    with tempfile.TemporaryDirectory(prefix="page-tail-pool-",dir="/dev/shm") as tmp:
        result=replay(Path(tmp),args.sdk.resolve(),args.flat_e464.resolve(),ledger)
    args.output.write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
