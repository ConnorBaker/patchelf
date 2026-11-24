"""Compare ordinary commands on two inherited readers and on a package importing Nix zlib.

Run compare.py and official.py in TMP_REVIEW first. Optional NIX_SCANNER is
the binary from editor/README.md. The path below matches the measured source.
"""
import os
from pathlib import Path
import re
import runpy
import struct
import subprocess
import sys

w = Path(os.environ["TMP_REVIEW"])
root = Path(os.environ["PROJECT_ROOT"])
kit = Path(__file__).resolve().parent.parent / "reback/store-references"
m = runpy.run_path(str(root / "research/compact-editor/shared-path-inventory/replay.py"))
profiles = [
    ("upstream", w/"upstream/patchelf", []),
    ("upstream-keep", w/"upstream/patchelf", ["--no-clobber-old-sections"]),
    ("selected", Path(os.environ.get('SELECTED',root/'editor/.lake/build/bin/patchelf')), []),
    ("erase", w/"erase-native", []),
    ("erase-keep", w/"erase-native", ["--no-clobber-old-sections"]),
    ("neighbor", w/"editor/.lake/build/bin/patchelf", []),
]
env = dict(os.environ, LD_BIND_NOW="1")
for k in ("LD_LIBRARY_PATH", "LD_PRELOAD"):
    env.pop(k, None)

def cmd(*argv):
    return subprocess.check_output(argv, env=env)

def change(tool, flags, path, source, out, *more):
    res = subprocess.run([tool,*flags,*more,"--set-rpath",path,"--output",out,source], capture_output=True)
    assert res.returncode==0 and res.stderr==b"", (tool, flags, res)
    assert cmd(tool,"--print-rpath",out)==path.encode()+b"\n"
    return res.stdout

def coords(path):
    b = path.read_bytes()
    sections = m["sections"](b)[2]
    strtab = sections[next(s[6] for s in sections if s[1]==11)]
    dyn = next(s for s in sections if s[1]==6)
    tags = {t:v for t,v in struct.iter_unpack("<QQ",b[dyn[4]:dyn[4]+dyn[5]])}
    i, r = next((i,s) for i,s in enumerate(sections) if s[1]==4 and s[3]==tags[7] and s[5]==tags[8])
    assert strtab[3]==tags[5] and strtab[5]==tags[10]
    return strtab[3], r[3], i, b[r[4]:r[4]+r[5]]

def addr_reads(path):
    code = """import ctypes as c,sys
l=c.CDLL(sys.argv[1])
for fn in (l.private_path,l.private_rela):
    fn.restype=c.c_void_p
    print(c.string_at(fn(),14).hex())
"""
    return cmd(sys.executable,"-c",code,path).decode().splitlines()

src = w/"both.so"
enrolled = w/"enrolled.so"
data = bytearray(src.read_bytes())
oldpool, oldrela, index, relocation = coords(src)
_,_,_,record,_ = m["pool"](src)
struct.pack_into("<HQQ",data,record+6,index,oldrela,14)
enrolled.write_bytes(data)
for before in (src,enrolled):
    old = addr_reads(before)
    print("address source",before.name,hex(oldpool),hex(oldrela),*old)
    for name, tool, flags in profiles:
        out = w/"addresses-edited"
        assert change(tool,flags,m["LONG"],before,out)==b""
        st,rel,_,rows = coords(out)
        # The relocation offsets are preserved by both Lean layouts. Upstream
        # may also perform independent relocation changes during its rewrite.
        result=addr_reads(out)
        assert rows==relocation
        expected=[*old]
        if name in ("upstream","erase"):
            expected[0]=(b"Z"*14).hex()
        if name=="neighbor" and before==src:
            expected[1]=b"big_rpath_that".hex()
            assert st==oldpool and rel!=oldrela
        else:
            assert st!=oldpool and rel==oldrela
        assert result==expected, (before,name,result)
        print("addresses",before.name,name,hex(st),hex(rel),rows==relocation,*result)

store=Path(os.environ.get("ZLIB","/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1"))
key=store.name[:32]
newdir="relocated-"+"n"*80
new="$ORIGIN/"+newdir
(w/newdir).mkdir(exist_ok=True)
(w/"provider.c").write_text('const char *zlibVersion(void){return "relocated-61";}\n')
cmd("cc","-shared","-fPIC","-Wl,-soname,libz.so.1",w/"provider.c","-o",w/newdir/"libz.so.1")
cmd("cc",kit/"consumer.c","-o",w/"consume","-ldl")
for shared in (False,True):
    oldpath=str(store/"lib")+(":a_symbol_name" if shared else "")
    (w/"importer.c").write_text((kit/"package.c").read_text()+"\nint a_symbol_name;\n")
    original=w/"importer.so"
    cmd("cc","-shared","-fPIC","-O2","-fuse-ld=bfd",f"-Wl,--build-id=none,--disable-new-dtags,-rpath,{oldpath}",
        w/"importer.c",f"-L{store}/lib","-l:libz.so.1","-o",original)
    source=original.read_bytes()
    ss=m["sections"](source)[2]; dyn=next(s for s in ss if s[1]==6)
    sym=next(s for s in ss if s[1]==11); st=ss[sym[6]]
    oldidx=next(v for t,v in struct.iter_unpack("<QQ",source[dyn[4]:dyn[4]+dyn[5]]) if t==15)
    _,idx,_,_,_=m["pool"](original)
    assert (source.index(0,st[4]+oldidx)==source.index(0,st[4]+idx))==shared
    for name,tool,flags in [("source",None,[])]+profiles:
        out=w/"importer-edited.so" if tool else original
        if tool:
            assert change(tool,flags,new,original,out)==b""
            oldout=w/"print-and-set.so"
            assert change(tool,flags,new,original,oldout,"--print-rpath")==oldpath.encode()+b"\n"
            assert oldout.read_bytes()==out.read_bytes()
        provider,path=cmd(w/"consume",out).decode().splitlines()
        expected=(w/newdir if tool else store/"lib")/"libz.so.1"
        assert Path(path).resolve()==expected.resolve()
        assert (provider=="relocated-61")==bool(tool)
        offsets=[x.start() for x in re.finditer(key.encode(),out.read_bytes())]
        count = 1 if not tool else int(shared and name.startswith("upstream"))*(1+int(name=="upstream-keep"))
        assert len(offsets)==count
        refs="unrun"
        if scanner:=os.environ.get("NIX_SCANNER"):
            refs=cmd(scanner,out,store.name,"11111111111111111111111111111111-absent").decode().strip() or "-"
            assert refs==(key if offsets else "-")
        print("nix",shared,name,"eligible",offsets,"NAR",refs,"provider",provider)
