"""Check the same mapped symbol through the selected reader, Linux exec, and glibc dlopen."""
import argparse
import ctypes
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent/"replay.py"))
GIT = Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
RECEIPT, = GIT.glob("research/**/product-7a3a11569/main.json.gz")
PIN = "7a3a11569c1993d8dc89d8575ec89fc439b809b3"


def run(*argv, **kwargs):
    return subprocess.check_output(argv,text=True,**kwargs).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bind(d,sdk,lib):
    ledger = json.loads(gzip.decompress(RECEIPT.read_bytes()))
    assert ledger["source"]==PIN and ledger["sdk"]["lean"]==digest(sdk/"lean")
    warm = lib is not None
    lib = lib or d/"lib"
    env = dict(os.environ,LEAN_PATH=str(lib))
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        row = ledger["modules"][name]
        for dep in row["direct"]:
            visit(dep)
        src = lib/row["source"]
        if not warm:
            src.parent.mkdir(parents=True,exist_ok=True)
            src.write_bytes(subprocess.check_output(["git","-C",GIT,"show",PIN+":lean/"+row["source"]]))
        assert digest(src)==row["sourceSHA"]
        if warm:
            for ext,h in row["facets"].items():
                assert digest(src.with_suffix(ext))==h
        else:
            run(sdk/"lean","--root="+str(lib),"-o",src.with_suffix(".olean"),src,cwd=lib,env=env)

    visit("Patchelf.Elf.MappedPathSet")
    run(sdk/"lean","--root="+str(HERE),"-DwarningAsError=true","-o",d/"Probe.olean",HERE/"Probe.lean",env=env)
    return env,len(seen)


def sample(d,sdk,editor,lib,upstream=None):
    assert platform.machine()=="aarch64" and platform.system()=="Linux" and os.sysconf("SC_PAGE_SIZE")==4096
    env,n = bind(d,sdk,lib)
    if editor.suffix==".zst":
        run("zstd","-qd","-o",d/"editor",editor)
        editor = d/"editor"
        editor.chmod(0o700)
    assert digest(editor)==PARENT["SELECTED"]
    static,phoff = PARENT["assemble"](d)
    product = d/"dyn"
    run("ld","-shared","-Bsymbolic","-z","max-page-size=4096","--build-id=none","--hash-style=both",
        "-soname","libsample.so","--disable-new-dtags","-rpath","/original/long","--strip-all",
        "-T",HERE/"dynamic.ld","-o",product,d/"probe.o")
    dyn = product.read_bytes()
    assert len(dyn)<2048 and struct.unpack_from("<Q",dyn,32)[0]==phoff
    cases = {}
    def measure(path, dynamic):
        run(editor,"validate",path)
        main = subprocess.run([path]).returncode
        row = dict(sha256=digest(path),bytes=path.stat().st_size,linuxMain=main)
        if dynamic:
            row["openedObject"] = int(run(sys.executable,"-c",
                'import ctypes,sys; print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),"sampled").value)',path))
            assert row["openedObject"]==0
        cases[path.name] = row
        return main
    for is_dyn,base,suffixes in [(False,static,[("before",b""),("sampled",b"5"),("neighbor",b"\x00\x35")]),
                                 (True,dyn.ljust(2048,b"\0"),[("before",b""),("zero",b"\0"),("sampled",b"5"),("neighbor",b"\x00\x35")])]:
        for flags in [5,7]:
            for label,suffix in suffixes:
                data = bytearray(base+suffix)
                struct.pack_into("<I",data,phoff+4,flags)
                path=d/f"{'dynamic' if is_dyn else 'static'}-{flags}-{label}"
                path.write_bytes(data)
                path.chmod(0o700)
                expected=53 if flags==5 and label=="sampled" else 0
                assert measure(path,is_dyn)==expected
                if is_dyn:
                    dst = d/(path.name+".fit")
                    run(editor,"--force-rpath","--set-rpath",".","--output",dst,path)
                    assert run(editor,"--print-rpath",dst)=="."
                    assert measure(dst,is_dyn)==expected
    grows = []
    for flags,label in [(5,"sampled"),(5,"before"),(7,"sampled"),(5,"zero"),(5,"neighbor")]:
        original=d/f"dynamic-{flags}-{label}"
        for text in ["$ORIGIN/../lib/long-directory-name","a"*256]:
            candidate=d/(original.name+".grow"+str(len(text)))
            run(editor,"--force-rpath","--set-rpath",text,"--output",candidate,original)
            assert run(editor,"--print-rpath",candidate)==text
            assert measure(candidate,True)==0
            assert candidate.read_bytes()[2048]==0
            grows.append((original,text,candidate))
    lean = [sdk/"lean","--run",HERE/"Probe.lean"]
    for line in run(*lean,*(d/k for k in cases),env=env).splitlines():
        path,typed=line.split("\t")
        cases[Path(path).name]["lean"]=typed
    original=d/"dynamic-5-before"
    published=d/"dynamic-5-before.fit"
    longer=d/"dynamic-5-sampled.fit"
    assert longer.read_bytes()==published.read_bytes()+b"5"
    for base,text,candidate in [(original,".",published),(original,".",longer),*grows]:
        assert run(*lean,"--check",base,text,candidate,env=env)=="check=ok"
    assert len(cases)==32 and all("lean" in c for c in cases.values())
    version=ctypes.CDLL(None).gnu_get_libc_version
    version.restype=ctypes.c_char_p
    if upstream:
        compare=runpy.run_path(str(HERE/"upstream.py"))["check"]
        result=compare(d/"dynamic-5-sampled",d/"dynamic-5-sampled.grow34",editor,upstream,
                       sdk/"lean",Path(env["LEAN_PATH"]),d)
        assert result==json.loads((HERE/"alternative.json").read_text())
    return dict(source=PIN,editor=digest(editor),modules=n,kernel=platform.release(),glibc=version().decode(),
                linker=run("ld","--version").splitlines()[0],page=4096,
                acceptedFromSameOriginal=[published.name,longer.name],cases=cases)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sdk",type=Path,required=True)
    p.add_argument("--editor",type=Path,required=True)
    p.add_argument("--lib",type=Path)
    p.add_argument("--upstream",type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="typed-page-tail-") as tmp:
        print(json.dumps(sample(Path(tmp),a.sdk.resolve(),a.editor.resolve(),a.lib.resolve() if a.lib else None,
                                a.upstream.resolve() if a.upstream else None),indent=2))
