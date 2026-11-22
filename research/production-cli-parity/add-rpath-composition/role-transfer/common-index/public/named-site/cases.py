"""The original scalar and first-NUL pool of each of three actual readers."""
from pathlib import Path
import ctypes
import hashlib
import json
import os
import shutil
import struct
import subprocess as sp
import sys

HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent))
import commands

def peers(source):
    b=bytearray(source)
    sh=commands.sections(b)
    for table,want in [(".rtpool",b"$ORIGIN:x\0"),(".dynstr",b"$NRIGIN:x\0")]:
        at=sh[table][2][4]+54
        assert b[at:at+10]==b"abcdefghij"
        b[at:at+10]=want
    return b

def shadowed(source, partial):
    b=bytearray(source);origin=0x30000;offset=0xfec0
    section=commands.sections(b)[".dynamic"][2]
    assert section[4]==offset and b[offset:offset+8]==struct.pack("<Q",1) and b[offset+32:offset+40]==struct.pack("<Q",29)
    copy=b[:0x10008]
    copy[offset:offset+16],copy[offset+32:offset+48]=copy[offset+32:offset+48],copy[offset:offset+16]
    b.extend(bytes(origin-len(b))+copy)
    head=64+4*56
    assert struct.unpack_from("<I",b,head)[0]==0x6474e551
    ph=[1,6,0x3ffff,0x1ffff,0x1ffff,1,1,65536] if partial else list(struct.unpack_from("<IIQQQQQQ",b,64+56))
    if not partial:ph[2]+=origin
    struct.pack_into("<IIQQQQQQ",b,head,*ph)
    return b

def once(sdk, lib, fixed, selected, work, three, sibling):
    work.mkdir()
    for name,data in [("separate",three.read_bytes()),("common",peers(three.read_bytes())),
                      ("partial",shadowed(peers(three.read_bytes()),True)),("full",shadowed(peers(three.read_bytes()),False))]:
        (work/name).write_bytes(data)
    shutil.copyfile(sibling,work/"libpkgdep.so")
    new=HERE.parents[3]/"checked-set-retry/Run.lean"
    env={k:v for k,v in os.environ.items() if k not in ("PATCHELF_DEBUG","LD_PRELOAD","LD_AUDIT","LD_LIBRARY_PATH")}
    def run(cmd,tier):return sp.run(cmd,capture_output=True,text=True,env=env|{"LEAN_PATH":str(tier)})
    def vm(tier,file,args):return run([sdk/"lean","--run",file,*args],tier)
    def live(src):
        p=run([sys.executable,"-B",__file__,"--guest",src],fixed)
        return p.stdout.strip() if not p.returncode else p.stderr.strip().splitlines()[-1]
    def observe(src):
        q=vm(fixed,HERE/"Observed.lean",[src])
        assert q.returncode==0,q.stderr
        return q.stdout.splitlines()
    results={}
    for k in ("separate","common","partial","full"):
        file=work/k;before=file.read_bytes()
        valid=run([selected,"validate",file],fixed)
        assert valid.returncode==0,(k,valid.stderr)
        orig=observe(file)
        obs=live(file)
        assert obs.startswith("37 "),obs
        row={"input":commands.sha(before),"sourceRoles":orig,"sourceGuest":obs}
        for title,leaf,stage,args in [
          ("old",new,lib,["--add-rpath","x","--output"]),
          ("new",new,fixed,["--add-rpath","x","--output"]),
          ("old-stage",HERE.parent/"Inspect.lean",lib,[]),
          ("new-stage",HERE.parent/"Inspect.lean",fixed,[]),
          *([(f"offered{i}",HERE/"Offered.lean",lib,[str(i)]) for i in [44,54]] if k=="common" else [])]:
            out=work/(k+"-"+title);out.write_bytes(b"sentinel")
            argv=[*args,out,file] if title in ["old","new"] else [file,*args,out] if args else [file]
            q=vm(stage,leaf,argv)
            cell={"exit":q.returncode,"stdout":q.stdout,"stderr":q.stderr,"sha":commands.sha(out.read_bytes())}
            if q.returncode or title.endswith("-stage"):
                assert out.read_bytes()==b"sentinel"
            else:
                assert run([selected,"validate",out],fixed).returncode==0
                cell.update(roles=observe(out),guest=live(out),changed=[(i,x,y) for i,(x,y) in enumerate(zip(before,out.read_bytes())) if x!=y])
            row[title]=cell
        assert before==file.read_bytes()
        results[k]=row
    common=results["common"];part=results["partial"]
    assert [common[k]["exit"] for k in ("old","new","offered44","offered54")]==[1,0,1,0]
    assert common["new"]["sha"]==common["offered54"]["sha"]=="bf6f5aa59f625fbab02ef81b91df9bd867726aac51a7082c6dc41e6c95ce84ee"
    assert part["new"]["changed"]==[(65256,65,54),(261832,65,27)]
    assert results["full"]["new"]["exit"]==results["separate"]["new"]["exit"]==1
    moved=work.with_name(work.name+"-moved");work.rename(moved)
    for k in ("common","partial"):
        output=moved/(k+"-new")
        assert live(output)==results[k]["new"]["guest"]
    (moved/"libpkgdep.so").rename(moved/"withdrawn")
    for k in ("common","partial"):
        assert "libpkgdep.so" in live(moved/(k+"-new"))
    return results

def guest(file):
    class LinkMap(ctypes.Structure):
        _fields_=[("l_addr",ctypes.c_size_t),("l_name",ctypes.c_void_p),("l_ld",ctypes.c_void_p)]
    lib=ctypes.CDLL(file)
    l=ctypes.POINTER(LinkMap)()
    assert ctypes.CDLL(None).dlinfo(ctypes.c_void_p(lib._handle),2,ctypes.byref(l))==0
    rows=ctypes.cast(l.contents.l_ld,ctypes.POINTER(ctypes.c_uint64))
    for i in range(256):
        if rows[2*i]==29:
            print(lib.value(),i,rows[2*i+1]);return
        assert rows[2*i]!=0
    raise ValueError("unterminated RUNPATH")

if __name__=="__main__":
    if sys.argv[1]=="--guest":guest(sys.argv[2])
    else: print(json.dumps(once(*map(lambda a:Path(a).resolve(),sys.argv[1:])),indent=1))
