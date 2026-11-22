"""Compare the source-derived ADD operand with a literal SET on the same file."""
import argparse
import gzip
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import struct
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
FIX = ROOT / "production-cli-parity/dual-path-provider/package-contract/all-runpaths/independent-readers/fixture.py"
DUP = next((ROOT / "denotation/page-tail").rglob("60-cli-path-occurrences.elf.gz"))
spec = importlib.util.spec_from_file_location("independent_roles", FIX)
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)
KEYS = {1:"NEEDED",14:"SONAME",15:"RPATH",29:"RUNPATH"}
EDITORS = {"upstream":"48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261",
           "selected":"9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981"}

def sha(b):
    return sha256(b).hexdigest()

def components(rows, arg):
    def last(tag):
        return next((v for k, v in reversed(rows) if k == tag), None)
    old = last("RUNPATH")
    if old is None:
        old = last("RPATH") or ""
    return old + ":" + arg if old else arg

def observe(path):
    b = path.read_bytes()
    sh = fixture.sections(b)
    sec = sh[".dynamic"][2]
    nominal = sh[".dynstr"][2]
    linked, = [s for i,_,s in sh.values() if i == sec[6]]
    n,stride,count = struct.unpack_from("<Q",b,32)[0],*struct.unpack_from("<HH",b,54)
    ph = [struct.unpack_from("<IIQQQQQQ",b,n+i*stride) for i in range(count)]
    dyn, = [p for p in ph if p[0] == 2]
    def rows(pos,size):
        result = []
        for t,v in struct.iter_unpack("<QQ",b[pos:pos+size//16*16]):
            if not t: break
            result.append((t,v))
        return result
    mapped_rows = rows(dyn[2],dyn[5])
    values = dict(mapped_rows)
    add,sz = values[5],values[10]
    def backing(va,size):
        hits = {p[2]+va-p[3] for p in ph if p[0]==1 and p[3]<=va and va+size<=p[3]+p[5]}
        assert len(hits)==1
        return hits.pop()
    def decode(rows,pool):
        out = []
        for t,v in rows:
            if t not in KEYS: continue
            end = pool.find(b"\0",v)
            out.append((KEYS[t],None if end==-1 else pool[v:end].decode("ascii")))
        return out
    named_rows = rows(sec[4],sec[5])
    at = backing(add,sz)
    return {"named":decode(named_rows,b[nominal[4]:nominal[4]+nominal[5]]),
            "linked":decode(named_rows,b[linked[4]:linked[4]+linked[5]]),
            "loaded":decode(mapped_rows,b[at:at+sz])}

def run(selected,upstream,w):
    def generate(*args,**kwargs):
        command = args[0]
        if "client.c" in command:
            command = [*command,"-Wl,-soname,$ORIGIN:x"]
        return original(command,**kwargs)
    original = sp.run
    with patch.object(fixture.subprocess,"run",generate):
        fixture.generate(w)
    (w/"dup").write_bytes(gzip.decompress(DUP.read_bytes()))
    # Each input differs from the same prior GNU DSO only in its two path rows.
    dup = (w/"dup").read_bytes()
    _,_,sec = fixture.sections(dup)[".dynamic"]
    pos = [(i,t,v) for i in range(sec[4],sec[4]+sec[5],16)
           for t,v in [struct.unpack_from("<QQ",dup,i)] if t in (15,29)]
    assert [t for _,t,_ in pos]==[29,15]
    for name,first,second,lastval in [("two-run",29,29,pos[1][2]),("two-r",15,15,pos[1][2]),
            ("empty-run",15,29,0),("trailing-colon",29,15,pos[1][2])]:
        b = bytearray(dup)
        struct.pack_into("<Q",b,pos[0][0],first)
        struct.pack_into("<QQ",b,pos[1][0],second,lastval)
        if name=="trailing-colon":
            ns=fixture.sections(b)[".dynstr"][2]
            i=ns[4]+pos[0][2]
            b[b.index(0,i)-1]=58
        (w/name).write_bytes(b)
    sp.run(["cc","-shared","-nostdlib","-fPIC","-Wl,--build-id=none","client.c","-L.","-Wl,--no-as-needed","-lpkgdep","-o","absent"],cwd=w,check=True)
    guest_env={k:v for k,v in os.environ.items() if k not in ["LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT"]}
    def guest(file):
        p=sp.run([sys.executable,"-c","import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())",file],
                 cwd=w,env=guest_env,text=True,capture_output=True)
        return p.stdout.strip() if not p.returncode else "missing provider" if "libpkgdep.so" in p.stderr else "guest failed"
    results={}
    for name,arg in [("client.so","x"),("control","x"),("split","x"),("path","x"),("dup","x"),
                     ("two-run","x"),("two-r","x"),("empty-run","x"),("trailing-colon",":x"),("absent",""),("dup","")]:
        src=w/name
        src_hash=sha(src.read_bytes())
        before=observe(src)
        operand=components(before["named"],arg)
        result={"source":src_hash,"before":before,"component":arg,"derived":operand}
        if name in ("control","split","path","client.so"):
            assert guest(src)=="37"
            sp.run([selected,"validate",src],check=True,capture_output=True)
        for kind,editor in [("upstream",upstream),("selected",selected)]:
            pair={}
            for op,request in [("add",arg),("set",operand)]:
                out=w/f"{name}-{kind}-{op}.out"
                out.write_bytes(b"destination")
                flags=["--"+op+"-rpath",request,"--output",out,src]
                p=sp.run([editor,*flags],text=True,capture_output=True)
                plain=out.read_bytes()
                out.write_bytes(b"destination")
                printed=sp.run([editor,"--print-rpath",*flags],text=True,capture_output=True)
                assert p.stdout=="" and (printed.returncode,printed.stderr)==(p.returncode,p.stderr)
                assert out.read_bytes()==plain
                row={"exit":p.returncode,"printBeforeEdit":printed.stdout,"stderr":p.stderr,"sha":sha(out.read_bytes())}
                if not p.returncode:
                    row["roles"]=observe(out)
                    if name in ("control","split","path","client.so"):
                        row["guest"]=guest(out)
                        assert row["guest"]=="37"
                        sp.run([selected,"validate",out],check=True,capture_output=True)
                else:
                    assert out.read_bytes()==b"destination"
                pair[op]=row
            result[kind]=pair
            a,s=pair["add"],pair["set"]
            if kind=="selected" and name in ("control","split","path"):
                assert a["exit"]==1 and "linked string-pool ownership differs" in a["stderr"] and s["exit"]==0
                assert ("RUNPATH",operand) in s["roles"]["linked"] and ("RUNPATH",operand) in s["roles"]["loaded"]
            else:
                assert a["exit"]==s["exit"]==0 and a["sha"]==s["sha"]
                if kind=="upstream" and name in ("control","split","path"):
                    assert ("RUNPATH",None) in a["roles"]["linked"] and ("RUNPATH",operand) in a["roles"]["loaded"]
        assert sha(src.read_bytes())==src_hash
        results[name+":"+arg]=result
    bad=bytearray(dup)
    struct.pack_into("<Q",bad,pos[1][0]+8,65535)
    (w/"bad-hidden").write_bytes(bad)
    dangling={}
    for kind,editor in [("selected",selected),("upstream",upstream)]:
        src=w/"bad-hidden"
        printed=sp.check_output([editor,"--print-rpath",src],text=True)
        assert printed=="/selected-long\n"
        out=w/"corrupted-case"
        out.write_bytes(b"destination")
        added=sp.run([editor,"--add-rpath","x","--output",out,src],text=True,capture_output=True)
        assert added.returncode==(1 if kind=="selected" else 0)
        if added.returncode: assert out.read_bytes()==b"destination"
        dangling[kind]={"print":printed,"addExit":added.returncode,"stderr":added.stderr}
    os.rename(w/"libpkgdep.so",w/"withdrawn")
    assert all(guest(w/p)=="missing provider" for p in ["control","control-selected-set.out","control-upstream-add.out"])
    return {"editors":EDITORS,"danglingShadowedRpath":dangling,"withdrawal":"original, selected SET, upstream ADD fail to load libpkgdep.so","cases":results}

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("selected","upstream"): ap.add_argument(n,type=Path)
    a=ap.parse_args()
    for n in EDITORS: assert sha(getattr(a,n).read_bytes())==EDITORS[n]
    with TemporaryDirectory(prefix="add-rpath-read-") as d:
        print(json.dumps(run(a.selected.resolve(),a.upstream.resolve(),Path(d)),indent=2))
