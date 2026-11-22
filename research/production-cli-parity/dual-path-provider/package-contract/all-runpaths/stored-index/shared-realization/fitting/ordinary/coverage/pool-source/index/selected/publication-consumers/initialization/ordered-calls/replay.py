"""Rebuild the small callback reader and its GNU ld package controls."""
import argparse
import ast
import ctypes
import gzip
import hashlib
import json
import os
import signal
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent/"replay.py"))
Reader, changed, run, sha = (PARENT[k] for k in ("Reader","changed","run","sha"))


def experiment(d, sdk, lib, selected, upstream):
    receipt = HERE.parent/"../../flag-publication/prepared-choice/native-3785b44c4/main.json.gz"
    assert sha(receipt) == "5db404c6e1ff2579d5835124d8ef8d2a7eea092d070d68f56bb866f15c4c2a57"
    ledger = json.loads(gzip.decompress(receipt.read_bytes()))
    assert sha(sdk/"lean") == ledger["sdk"]["lean"]
    warm = lib is not None
    lib = lib or d/"lib"
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"], LEAN_PATH=os.pathsep.join(map(str,[d,lib])))
    seen = set()

    def verify(name):
        if name in seen:
            return
        seen.add(name)
        m = ledger["modules"][name]
        base = lib/name.replace(".","/")
        for dep in m["direct"]:
            verify(dep)
        src = Path(str(base)+".lean")
        if not warm:
            src.parent.mkdir(parents=True,exist_ok=True)
            data = subprocess.check_output(["git","-C",HERE,"show",ledger["source"]+":lean/"+m["source"]])
            assert hashlib.sha256(data).hexdigest()==m["sourceSHA"]
            src.write_bytes(data)
            run([sdk/"lean","--root="+str(lib),"-o",str(base)+".olean",src],cwd=lib,env=env)
        for ext, digest in {".lean": m["sourceSHA"], **(m["facets"] if warm else {})}.items():
            assert sha(Path(str(base)+ext)) == digest

    verify("Patchelf.Elf.PathSymbolNames")
    for name in ["InitCalls","Cases"]:
        (d/(name+".lean")).write_bytes((HERE/(name+".lean")).read_bytes())
        run([sdk/"lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],cwd=d,env=env)
    run([sdk/"leanchecker","--fresh","InitCalls"],cwd=d,env=env)
    assert sha(selected) == PARENT["SELECTED"] and sha(upstream).startswith("48efde6a")
    run(["gcc","-fPIC","-O0","-fno-stack-protector","-fvisibility=hidden",
         "-fno-asynchronous-unwind-tables","-c",HERE.parent/"consumer.c","-o",d/"fixture.o"])
    expected = {}

    def case(p, init="112", fini="212", err=None, load=True):
        expected[p] = (init, fini, err, load)

    for early, stripped in [(False,False),(True,False),(True,True)]:
        src = PARENT["fixture"](d,early,stripped)
        case(src)
        for label, editor in [("selected",selected),("upstream",upstream)]:
            out = d/(src.stem+"-"+label+".so")
            run([editor,"--force-rpath","--set-rpath",PARENT["REQUEST"],"--output",out,src])
            assert run([editor,"--print-rpath",out]) == PARENT["REQUEST"]
            case(out,err="expected one RELATIVE call-slot assignment" if early and label=="upstream" else None)
            if early and label=="upstream":
                old, moved = Reader(src), Reader(out)
                fixed = d/(src.stem+"-fixed.so")
                changed(moved,fixed,[(moved.relas[old.value(25)+i][0],moved.value(25)+i) for i in (0,8)])
                case(fixed)

    # The first PT_LOAD carries the selected RELATIVE slots on this original.
    stripped = Reader(d/"stripped.so")
    assert stripped.ph[0][:2] == (1,6)
    assert stripped.ph[0][3] <= stripped.value(25) < stripped.ph[0][3]+stripped.ph[0][5]
    data = bytearray(stripped.data)
    struct.pack_into("<I",data,stripped.get("<Q",32)+4,4)
    readonly = d/"stripped-readonly.so"
    readonly.write_bytes(data)
    case(readonly)

    b = Reader(d/"source.so")
    a = b.value(25)
    first, second = (b.names[k] for k in ["first","second"])
    rel = b.relas[a][0]
    ptr = b.tags[25][0]
    def variant(name, writes, *args, **kwargs):
        p = d/(name+".so")
        changed(b,p,writes)
        case(p,*args,**kwargs)
        return p

    # A detached copy inside a new page-aligned LOAD. Only the PT_DYNAMIC copy elects
    # reverse_order. SHT_DYNAMIC and its original bytes remain unchanged.
    clone = bytearray(b.data)
    off, va = 0x20000, 0x30000
    assert len(clone) < off
    dynamic, = [p for p in b.ph if p[0]==2]
    body = clone[dynamic[2]:dynamic[2]+dynamic[5]]
    struct.pack_into("<Q",body,ptr-dynamic[2],b.names["reverse_order"])
    clone.extend(bytes(off-len(clone))+body)
    ph = b.get("<Q",32)
    for i,p in enumerate(b.ph):
        if p[0] in [2,0x6474e551]:
            kind = 2 if p[0]==2 else 1
            struct.pack_into("<II6Q",clone,ph+56*i,kind,6,off,va,va,len(body),len(body),8 if kind==2 else 65536)
    clone_path = d/"fresh-dynamic.so"
    clone_path.write_bytes(clone)
    case(clone_path,"121")
    same = variant("different-base",[(ptr,b.names["same_order"])])
    rev = variant("different-order",[(ptr,b.names["reverse_order"])],"121")
    variant("fixed-base-new-addends",[(rel+16,second),(b.relas[a+8][0]+16,first)],"121")
    variant("old-slot-all-ones",[(b.offset(a,8),2**64-1)])
    variant("empty-arrays",[(b.tags[27][0],0),(b.tags[28][0],0)],"1","2")
    variant("bad-length",[(b.tags[27][0],9)],err="unsupported call array extent",load=False)
    variant("duplicate-destination",[(b.relas[b.names["same_order"]][0],a)],err="expected one RELATIVE call-slot assignment",load=False)
    variant("unsupported-info",[(rel+8,1026)],err="requires aligned AArch64 RELATIVE",load=False)
    variant("relative-into-rela",[(rel,b.value(7))],err="self-modifying RELA table",load=False)
    variant("relative-into-dynamic",[(rel,b.tags[25][0] + next(p[3]-p[2] for p in b.ph if p[0]==2))],
            err="relocation changes active DYNAMIC backing",load=False)
    variant("duplicate-init",[(b.tags[13][0]-8,12)],err="ambiguous direct call",load=False)
    variant("unsupported-tag",[(b.tags[13][0]-8,0x60001000)],err="outside supported RELA DYNAMIC tags",load=False)
    variant("zero-addend",[(rel+16,0)],"102")
    pc = b.offset(first,28)
    cut = b.data[pc:pc+28].index(struct.pack("<I",0x52800020))
    mutated = bytearray(b.data)
    struct.pack_into("<I",mutated,pc+cut,0x52800040)
    code = d/"changed-code.so"
    code.write_bytes(mutated)
    case(code)
    for src in [same,rev]:
        dst = d/(src.stem+"-selected.so")
        run([selected,"--force-rpath","--set-rpath",PARENT["REQUEST"],"--output",dst,src])
        case(dst,*expected[src])

    labels = [Reader(d/name).names for name in ["source.so","early.so"]]
    def names(p):
        return labels[int(p.stem.startswith(("early","stripped")))]
    words = [f"{p};{names(p)['first']};{names(p)['second']}" for p in expected]
    text = run([sdk/"lean","--run",d/"Cases.lean",*words],cwd=d,env=env)
    results = {}
    for line in text.splitlines():
        filename, status, *cells = line.split("\t")
        p = Path(filename)
        init, fini, err, load = expected[p]
        if p.stem=="zero-addend":
            attempt = subprocess.run([sys.executable,HERE.parent/"observe.py",p],capture_output=True,timeout=10)
            assert attempt.returncode in (-signal.SIGILL,-signal.SIGSEGV)
            guest = signal.Signals(-attempt.returncode).name
        else:
            guest = PARENT["observe"](p) if load else None
        if err:
            assert status=="error" and cells==[err], (p,cells,err)
            if load:
                assert guest=="SIGSEGV"
        else:
            assert status=="ok" and int(cells[0])==10
            digit = {names(p)["first"]:"1",names(p)["second"]:"2",0:"0"}
            assert ["".join(digit[i] for i in ast.literal_eval(w)) for w in cells[1:3]] == [init,fini]
            assert cells[3] == init+","+fini
            if p.stem!="zero-addend":
                assert guest == ("SIGSEGV" if p==readonly else [222,222] if p==code else [int(init),int(fini)])
        results[p.stem] = dict(sha256=sha(p),observation=cells,loader=guest)
    assert len(results)==len(expected)
    libc = ctypes.CDLL(None).gnu_get_libc_version
    libc.restype = ctypes.c_char_p
    return dict(product=ledger["source"],selected=sha(selected),upstream=sha(upstream),glibc=libc().decode(),
                sourceFiles=len(seen)+1,sourceLines=sum(ledger["modules"][n]["physical"] for n in seen)+len((HERE/"InitCalls.lean").read_text().splitlines()),
                edges=sum(len(ledger["modules"][n]["direct"]) for n in seen)+1,cases=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for key in ("sdk","lib","selected","upstream"):
        parser.add_argument("--"+key,type=Path,required=key!="lib")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="init-calls-") as tmp:
        print(json.dumps(experiment(Path(tmp),*(p.resolve() if p else None for p in vars(args).values())),indent=2))
