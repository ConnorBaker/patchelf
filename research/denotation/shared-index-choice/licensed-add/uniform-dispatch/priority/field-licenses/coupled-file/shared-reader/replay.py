"""Rebind the single path-name interpreter on both the actual and sparse file clients."""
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

here = Path(__file__).resolve().parent
base = runpy.run_path(str(here.parent/"replay.py"))
old = base["graph"]
receipt = json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
graph = {n:v for n,v in (old|receipt["changed"]).items() if n not in receipt["retired"]}
relative = Path("Patchelf/Elf/PathSymbolNames.lean")


def controls(sdk, work, env, stage):
    rows = base["exercise"](sdk,work,env,stage)
    assert rows==json.loads((here.parent/"results.json").read_bytes())
    data=(stage/"128-1.src").read_bytes()
    (stage/"terminal-pht-file").write_bytes(data)
    observer=runpy.run_path(str(here.parents[2]/"address-observer.py"))
    shoff=struct.unpack_from("<Q",data,40)[0]
    def word(name,fmt,offset,value):
        buf=bytearray(data)
        struct.pack_into(fmt,buf,offset,value)
        (stage/name).write_bytes(buf)
    word("bad-table","<Q",40,2**63)
    word("bad-link","<I",shoff+64*observer["sections"](data)[".dynamic"][0]+40,2**31)
    phoff=struct.unpack_from("<Q",data,32)[0]
    size,count=struct.unpack_from("<HH",data,54)
    p,=[phoff+i*size for i in range(count) if struct.unpack_from("<I",data,phoff+i*size)[0]==2]
    word("without-pt-dynamic","<I",p,0)
    (stage/"not-elf").write_bytes(b"anything")
    files=["terminal-pht-file","bad-table","bad-link","not-elf","without-pt-dynamic"]
    output=sp.check_output([sdk/"lean","--run",here/"UseCase.lean",*files],cwd=stage,env=env,text=True)
    assert output==(here/"uses.log").read_text()


def replay(sdk, parents, stage):
    w=stage/"candidate"
    w.mkdir()
    (stage/"version").write_bytes(base["git"]("version"))
    def check(f,h):
        assert hashlib.sha256(f.read_bytes()).hexdigest()==h,f
    for n,row in old.items():
        rel=Path(*n.split(".")).with_suffix(".lean")
        src=next(p/rel for p in parents if (p/rel).is_file())
        dest=w/rel
        dest.parent.mkdir(exist_ok=True,parents=True)
        for ext,h in {".lean":row["sha256"],**row["facets"]}.items():
            check(src.with_suffix(ext),h)
            if n not in receipt["retired"]:
                shutil.copyfile(src.with_suffix(ext),dest.with_suffix(ext))
    old_text=(w/relative).read_text()
    prev=old_text[old_text.index("def pathNameSourceFor"):old_text.index("def pathNameSource :=")]
    (w/"ReaderEquivalence.lean").write_text("import Patchelf.Elf.PathSymbolNames\nopen Patchelf Elf ClassView\nnamespace ReaderComparator\n"+
        prev.replace("def pathNameSourceFor","def previous")+(here/"equivalence.inc").read_text())
    sp.run(["patch","-s","-p2","-i",here/"product.patch"],cwd=w,check=True)
    sp.run(["patch","-s","-p1","-i",here/"proof.patch"],cwd=w,check=True)
    shutil.copyfile(here.parent/"JoinedCase.lean",w/"JoinedCase.lean")
    env=dict(os.environ,LEAN_PATH=str(w),PATH=f"{sdk}:{os.environ['PATH']}")
    dirty={"Patchelf.Elf.PathSymbolNames","Acquire","StageFresh","ReaderEquivalence"}
    while added := {n for n,r in graph.items() if dirty.intersection(r["imports"])} - dirty:
        dirty.update(added)
    total=len(dirty)
    for n,row in graph.items():
        f=w/Path(*n.split("."))
        check(f.with_suffix(".lean"),row["sha256"])
        if n in dirty:
            for ext in row["facets"]:
                f.with_suffix(ext).unlink(missing_ok=True)
    def build(n):
        f=Path(*n.split("."))
        flags=["-DElab.async=false"] if n in {"Joined","ReaderEquivalence"} else ["-j1"]
        sp.run([sdk/"lean","-DwarningAsError=true",*flags,"-o",f.with_suffix(".olean"),f.with_suffix(".lean")],cwd=w,env=env,check=True)
    def bound(n):
        f=Path(*n.split("."))
        for ext,h in graph[n]["facets"].items():
            check(w/f.with_suffix(ext),h)
        out=sp.check_output([sdk/"lean","--deps",f.with_suffix(".lean")],cwd=w,env=env,text=True)
        imports={".".join(p.relative_to(w).with_suffix("").parts)
                 for s in out.splitlines() if (p:=Path(s)).is_relative_to(w)}
        assert imports==set(graph[n]["imports"]),n
    with ThreadPoolExecutor(6) as pool:
        while dirty:
            batch=sorted(n for n in dirty if not dirty.intersection(graph[n]["imports"]))
            assert batch
            list(pool.map(build,batch))
            dirty.difference_update(batch)
        list(pool.map(bound,graph))
    for n in ["Joined","ReaderEquivalence"]:
        sp.run([sdk/"leanchecker","--fresh",n],cwd=w,env=env,check=True)
    sp.run([sdk/"lean","-DwarningAsError=true",here/"Audit.lean"],cwd=w,env=env,check=True)
    controls(sdk,w,env,stage)
    print(f"{total} affected or added modules rebuilt, eight public comparisons and fifteen reader checks matched.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path)
    parser.add_argument("--parent",action="append",type=Path,help="one or more verified 2038 coupled-file roots, in lookup order")
    args=parser.parse_args()
    sdk=args.sdk.resolve()
    with tempfile.TemporaryDirectory(prefix="elf-one-name-reader-") as tmp:
        stage=Path(tmp)
        parents=args.parent
        if not parents:
            parent=stage/"previous"
            parent.mkdir()
            root,_=base["replay"](sdk,None,parent)
            parents=[root]
        replay(sdk,[p.resolve() for p in parents],stage)
