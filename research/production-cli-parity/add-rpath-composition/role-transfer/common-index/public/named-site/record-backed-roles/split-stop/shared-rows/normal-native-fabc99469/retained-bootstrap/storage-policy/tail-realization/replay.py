"""Build the VM-only tail comparison and execute the GNU freestanding cases on native AArch64."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = "fabc9946909fcef9f580669727a660fcfb23b0ac"
REPO = next(p.parent for p in HERE.parents if p.name == "research")
ROOT = HERE.parents[1]/"root-review"
GNU = runpy.run_path(str(ROOT/"freestanding.py"))
sha = lambda b: hashlib.sha256(b).hexdigest()
changed = json.loads((HERE/"bindings.json").read_text())

def build(sdk, loan, w):
    roster = json.loads(gzip.decompress((HERE.parent/"bindings.json.gz").read_bytes()))
    target = w/"normal"
    target.mkdir()
    git = lambda path: sp.check_output(["git","-C",REPO,"show",SOURCE+":"+path])
    (w/"version").write_bytes(git("version"))
    env = os.environ | {"LEAN_PATH":str(target)}
    for name,row in roster.items():
        leaf = Path(name.replace(".","/")+".lean")
        out = target/leaf
        out.parent.mkdir(parents=True,exist_ok=True)
        if name == "Patchelf.Elf.BootstrapPrefix":
            data = (HERE.parent/"BootstrapPrefix.lean").read_bytes()
        elif name.startswith("Cli."):
            vendor = REPO/"research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/normal-public/vendor"
            data = gzip.decompress((vendor/(name+".lean.gz")).read_bytes())
        else:
            data = git("lean/"+str(leaf))
        out.write_bytes(data)
        if name == "Patchelf.CLI.Flags":
            sp.run(["patch","-sp1","-i",HERE.parent/"flags.patch"],cwd=target,check=True)
        assert sha(out.read_bytes()) == row["src"], name
        if loan and name not in changed:
            for ext,h in row["facets"].items():
                donor=(loan/leaf).with_suffix(ext)
                assert sha(donor.read_bytes()) == h
                try: os.link(donor.resolve(),out.with_suffix(ext))
                except OSError: shutil.copyfile(donor,out.with_suffix(ext))
    sp.run(["patch","-sp1","-i",HERE/"tail.patch"],cwd=target,check=True)
    graph = roster | changed
    def compile(n):
        leaf=Path(n.replace(".","/")+".lean")
        assert sha((target/leaf).read_bytes()) == graph[n]["src"]
        sp.run([sdk/"lean","-DwarningAsError=true","-o",leaf.with_suffix(".olean"),leaf],cwd=target,env=env,check=True)
        for ext,h in graph[n]["facets"].items():
            assert sha((target/leaf.with_suffix(ext)).read_bytes()) == h,(n,ext)
    todo = set(changed if loan else graph)
    while todo:
        layer=sorted(n for n in todo if not todo.intersection(graph[n]["imports"]))
        assert layer
        with ThreadPoolExecutor(4) as workers: list(workers.map(compile,layer))
        todo.difference_update(layer)
    return target

def measure(sdk, prefix, w):
    env = {"LEAN_PATH":str(prefix),"PATH":os.defpath,"LC_ALL":"C"}
    def run(args,check=True):
        return sp.run(args,cwd=w,env=env,timeout=30,capture_output=True,text=True,check=check)
    def link(file, page, prior, relro, obj):
        run(["ld","-shared","--build-id=none","-z",f"max-page-size={page}","-z",relro,
             "-e","_start",*(["-rpath","/old"] if prior else []),"-o",file,obj])
    def execute(file):
        return run([file],False).returncode
    def cli(file, label, watch=None):
        dest=w/(label+".out");dest.write_bytes(b"sentinel");dest.chmod(0o750)
        stamp=dest.stat().st_mtime_ns
        sha0=sha(file.read_bytes())
        driver=[HERE.parents[1]/"Run.lean"] if watch is None else [HERE/"Watched.lean",str(watch)]
        r=run([sdk/"lean","--run",*driver,"--add-rpath","$ORIGIN/lib","--output",dest,file],False)
        assert sha(file.read_bytes()) == sha0
        result={"source":sha0,"sourceExit":execute(file),"rc":r.returncode,"stderr":r.stderr.strip()}
        if r.returncode:
            assert dest.read_bytes()==b"sentinel" and dest.stat().st_mtime_ns==stamp
            return result
        a=file.read_bytes();b=dest.read_bytes();roots=GNU["table_and_pool"](a)
        result.update(size=[len(a),len(b)],out=sha(b),exit=execute(dest),path=GNU["read_path"](dest),
                      oldAddressed=[GNU["backed"](a,*x)==GNU["backed"](b,*x) for x in roots],
                      views=run([sdk/"lean","--run",HERE/"Compare.lean",file,dest]).stdout.strip())
        return result
    for n in ["exit","check152","check154","bss"]:
        text=(HERE/(("check152" if n=="check154" else n)+".s")).read_text()
        if n=="check154":text=text.replace("#152","#154")
        (w/(n+".s")).write_text(text)
        run(["as",n+".s","-o",n+".o"])
    old=json.loads((ROOT/"freestanding-storage.json").read_text());results={}
    for page in [4096,65536]:
        for prior in [False,True]:
            for mode in ["relro","norelro"]:
                key=f"{page}-{prior}-{mode}";src=w/key
                link(src,page,prior,mode,"exit.o");v=cli(src,key)
                assert v["source"]==old[key]["original"] and v["exit"]==v["sourceExit"]==43
                assert v["oldAddressed"]==[True,True] and v["path"]==[("/old:" if prior else "")+"$ORIGIN/lib"]
                if mode=="relro":assert v["out"]==old[key]["candidate"]["sha256"]
                else:assert old[key]["candidate"]["command"]==1 and old[key]["native"]["old_table_pool_identical"]==[False,False]
                results[key]=v
    for k in [152,154]:
        src=w/f"check{k}"
        link(src,4096,False,"norelro",src.name+".o")
        results[src.name]=cli(src,src.name)
        results[src.name+"-registered"]=cli(src,src.name+"-registered",k)
    assert results["check152"]["sourceExit"] != results["check152"]["exit"]
    assert results["check152-registered"]["rc"]==1 and results["check154-registered"]["exit"]==0
    src=w/"bss"
    link(src,4096,False,"norelro","bss.o")
    results["bss"]=cli(src,"bss")
    assert results["bss"]["sourceExit"]==43 and results["bss"]["rc"]==1
    data=bytearray(src.read_bytes());row,rw=next((i,r) for i,r in GNU["headers"](data) if r[:2]==(1,6))
    assert rw[5]+32 < rw[6]
    struct.pack_into("<Q",data,row+32,rw[5]+32)
    exposed=w/"bss-exposed";exposed.write_bytes(data);exposed.chmod(0o750)
    results["exposed"]={"exit":execute(exposed),"source":sha(data),"bssOffset28NowFile":data[rw[2]+rw[5]+28]}
    assert results["exposed"]["exit"]==46
    padded=w/"padded";padded.write_bytes((w/"4096-False-norelro").read_bytes()+bytes(4096));padded.chmod(0o750)
    results["padded"]=cli(padded,"padded")
    assert results["padded"]["exit"]==43 and results["padded"]["views"].startswith("(false, true, false, true,")
    src=w/"4096-False-norelro";va=GNU["table_and_pool"]((w/"4096-False-norelro.out").read_bytes())[0][0]
    for i in [0,1]:
        results[f"rounded-eof+{i}"]=cli(src,f"eof-{i}",va+i)
    assert results["rounded-eof+0"]["rc"]==1 and results["rounded-eof+1"]["exit"]==43
    return results

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path)
    parser.add_argument("--prefix",type=Path,help="Optional storage-policy or fabc VM with the 144 unchanged compiler bindings.")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="add-tail-vm-") as tmp:
        w=Path(tmp);sdk=args.sdk.resolve()
        p=build(sdk,args.prefix.resolve() if args.prefix else None,w)
        actual=measure(sdk,p,w)
        assert actual==json.loads((HERE/"cases.json").read_text())
        print("All 17 public, process and cell controls matched.")
