"""Compare six ordinary edits and the loader reads that distinguish the three constructions."""
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
COMPACT = HERE.parents[2]
REPO = COMPACT.parents[1]
ELF = runpy.run_path(str(COMPACT/"foreign-path-inventory/active-storage/replay.py"))["ELF"]
PATH = "/foo:/bar:/xxxxxxxxxxxxxxx"
LOADER = "/lib/ld-linux-aarch64.so.1"
REQUEST = ["--page-size","4096","--set-interpreter",LOADER,"--set-rpath",PATH]
ZERO, REGIONS, DEBUG, MAPPED, SYSROOT, QEMU = (Path(p).resolve() for p in sys.argv[1:])
TOOLS = {"selected": ZERO, "regions": REGIONS, "debug": DEBUG, "mapped": MAPPED}
OBSERVERS = {"alpha": COMPACT/"foreign-path-inventory/alpha-ia64/watch.c",
             "sh4": COMPACT/"foreign-path-inventory/sh4/observed.c", "mipsel": HERE/"mips-watch.c"}

def run(args, cwd, expect=0, env=None):
    p = subprocess.run(args,cwd=cwd,capture_output=True,timeout=30,env=env)
    assert p.returncode == expect, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout

def elf(w, arch):
    dest = w/arch
    dest.write_bytes(run(["git","show","2b4b49d36:tests/no-rpath-prebuild/no-rpath-"+arch],REPO))
    dest.chmod(0o755)
    return dest

def edit(w, src, tool, request, expected=0):
    out = w/(src.name+"-"+tool)
    exe = TOOLS[tool]
    original = run([exe,"--print-interpreter","--print-rpath",src], w)
    for printed in [False, True]:
        out.write_bytes(b"sentinel")
        out.chmod(0o755)
        flags = ["--print-interpreter","--print-rpath"] if printed else []
        text = run([exe,*flags,*request,"--output",out,src],w,expected)
        if not expected:
            assert text == (original if printed else b"")
        else:
            assert out.read_bytes() == b"sentinel"
        if printed:
            assert out.read_bytes() == previous
        else:
            previous = out.read_bytes()
    return out

def guest(w, arch):
    triplet = "sparc64-linux-gnu" if arch=="sparc" else arch+"-linux-gnu"
    interp = "ld.so.1" if arch in ["mips","mipsel","powerpc"] else "ld-linux.so.2"
    libc = "libc.so.6.1" if arch=="alpha" else "libc.so.6"
    lib = SYSROOT/"usr"/triplet/("lib32" if arch=="sparc" else "lib")
    root = w/("guest-"+arch)
    (root/"lib").mkdir(parents=True)
    (root/"foo").mkdir()
    shutil.copy2(lib/interp,root/"lib"/interp)
    shutil.copy2(lib/libc,root/"foo"/libc)
    (root/LOADER[1:]).symlink_to(interp)
    if arch == "mipsel":
        (root/"lib/ld.so.2").symlink_to(interp)
    if arch in OBSERVERS:
        tools = SYSROOT/"usr/bin"
        env = dict(os.environ, LD_LIBRARY_PATH=str(SYSROOT/"usr/lib/aarch64-linux-gnu"))
        cc = SYSROOT/"usr/libexec/gcc-cross"/triplet/"13/cc1"
        flags = ["-mabi=32","-mabicalls"] if arch=="mipsel" else []
        run([cc,"-quiet","-fPIC","-O2",*flags,OBSERVERS[arch],"-o","watch.s"],w,env=env)
        run([tools/(triplet+"-as"),*(["-32"] if arch=="mipsel" else []),"watch.s","-o","watch.o"],w,env=env)
        run([tools/(triplet+"-ld"),"-shared","watch.o","-o",root/"lib/watch.so"],w,env=env)
    return [QEMU/("qemu-"+({"sparc":"sparc32plus","powerpc":"ppc"}.get(arch,arch))),"-L",root]

def launch(q, file, *, previous=False, preload=True):
    env = {k:v for k,v in os.environ.items() if k not in {"LD_LIBRARY_PATH","LD_PRELOAD","LD_BIND_NOW","QEMU_SET_ENV","QEMU_LD_PREFIX"}}
    args = (["-E","LD_LIBRARY_PATH=/foo"] if previous else [])+(["-E","LD_PRELOAD=/lib/watch.so"] if preload else [])
    return [run([*q,*args,*mode,file],file.parent,env=env) for mode in [[],["-E","LD_BIND_NOW=1"]]]

def check(w):
    outputs = {}
    for name, tool in TOOLS.items(): print(name, hashlib.sha256(tool.read_bytes()).hexdigest())
    for arch in ["alpha","mips","mipsel","powerpc","sh4","sparc"]:
        src = elf(w,arch)
        outputs[arch] = {k:edit(w,src,k,REQUEST) for k in TOOLS}
        for k, out in outputs[arch].items():
            assert run([TOOLS[k],"--print-interpreter","--print-rpath",out],w) == (LOADER+"\n"+PATH+"\n").encode()
            assert run([TOOLS[k],"--print-needed",out],w) == run([TOOLS[k],"--print-needed",src],w)
        hashes = [hashlib.sha256(p.read_bytes()).hexdigest() for p in outputs[arch].values()]
        assert (hashes[0]==hashes[1]) == (arch not in {"alpha","sh4"})
        assert hashes[0]==hashes[2]==hashes[3]
        print(arch,*hashes)
    guests = {arch:guest(w,arch) for arch in outputs}
    for arch in ["alpha","sh4"]:
        q = guests[arch]
        original = launch(q,w/arch,previous=True)
        assert all(b"debug=1\nHello world" in x for x in original)
        for k, f in outputs[arch].items():
            actual = launch(q,f)
            assert actual == ([x.replace(b"debug=1",b"debug=0") for x in original] if k=="regions" else original)
            print(arch,k,[x.splitlines()[0].decode() for x in actual])
    # One nonzero originally unused local GOT word now refers to the old interpreter spelling.
    src = w/"mipsel-leaf"
    raw = bytearray((w/"mipsel").read_bytes())
    e = ELF(raw)
    assert e.named[".got"][4]+7*4 == 0x84c and raw[0x84c:0x850] == bytes(4)
    assert e.named[".interp"][3] == 0x400154 and e.body(".interp")==b"/lib/ld.so.1\0"
    struct.pack_into("<I",raw,0x84c,0x400154)
    original = (w/"mipsel").read_bytes()
    assert [i for i,(a,b) in enumerate(zip(raw,original,strict=True)) if a!=b] == [2124,2125,2126]
    plain = edit(w,w/"mipsel","selected",["--set-interpreter","/lib/ld.so.2"])
    assert plain.read_bytes()[0x154:0x161] == b"/lib/ld.so.2\0"
    src.write_bytes(raw); src.chmod(0o755)
    q = guests["mipsel"]
    old = launch(q,src,previous=True)
    assert old == [b"GOT interpreter leaf=1\nHello world\n"]*2
    for k in TOOLS:
        out = edit(w,src,k,["--set-interpreter","/lib/ld.so.2"])
        assert run([TOOLS[k],"--print-interpreter",out],w)==b"/lib/ld.so.2\n"
        expected_leaf = b"/lib/ld.so.1\0" if k=="selected" else b"/lib/ld.so.2\0"
        assert out.read_bytes()[0x154:0x161] == expected_leaf
        obs = launch(q,out,previous=True)
        assert obs == (old if k=="selected" else [x.replace(b"leaf=1",b"leaf=2") for x in old])
        print("MIPS GOT",k,obs[0].splitlines()[0].decode())
    # Remove only SHF_WRITE from the section containing the first JMPREL destination.
    for arch,q in guests.items():
        raw = bytearray((w/arch).read_bytes()); e = ELF(raw)
        table = next(s for n,s in e.named.items() if n in (".rela.plt",".rel.plt"))
        va = e.read(e.word,table[4])[0]
        label,sec = next((n,s) for n,s in e.named.items() if s[2]&2 and s[3]<=va<s[3]+s[5])
        assert sec[2]&1 and any(p[0]==1 and p[1]&2 and p[3]<=va<p[3]+p[6] for p in e.ps)
        struct.pack_into(e.order+e.word,raw,e.sh+e.se*e.ss.index(sec)+8,sec[2]&~1)
        src=w/(arch+"-section-ro"); src.write_bytes(raw); src.chmod(0o755)
        assert launch(q,src,previous=True,preload=False)==[b"Hello world\n"]*2
        for k in TOOLS:
            works = k in ("selected","mapped")
            out=edit(w,src,k,REQUEST,int(not works))
            if works: assert launch(q,out,preload=False)==[b"Hello world\n"]*2
            print(arch,label,"SHF_WRITE cleared",k,"published and ran" if works else "refused; sentinel intact")

with tempfile.TemporaryDirectory(prefix="patchelf-region-guests-") as tmp:
    check(Path(tmp))
