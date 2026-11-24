"""Compare byte outputs and real imports, exercising the ordinary numeric query."""
import importlib.util
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("fitting_package", HERE.parents[3] / "check.py")
pkg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pkg)


def check(work, stage, baseline, candidate):
    env = dict(os.environ, LEAN_PATH=str(stage) + ":" + str(candidate.parents[3] / ".lake/build/lib/lean"))
    pkg.providers(work)
    for name, offset in (("leading",0),("directory",8)):
        src = work / (name+".so")
        pkg.build(work, src, 0, False, True)
        _, va, _, _ = pkg.facts(src.read_bytes())
        pkg.build(work, src, va+offset, False, True)
    pkg.run(["objcopy","--strip-debug","leading.so","stripped.so"], work)
    data = bytearray((work / "leading.so").read_bytes())
    assert struct.unpack_from("<I",data,464) == (7,)
    struct.pack_into("<I",data,464,8)
    (work / "suffix.so").write_bytes(data)
    for directory, orig, suffix in (("original-long-provider",17,41),("new",29,43)):
        home = work / directory
        (home / "provider.c").write_text(f"int answer(void){{return {orig};}}\nint nswer(void){{return {suffix};}}\n")
        pkg.run(["cc","-shared","-nostdlib","-fPIC","-Wl,--build-id=none,-soname,libfit.so",
                 "provider.c","-o","libfit.so"],home)
        (home / "versions").write_text("FIT_1 { global: answer; }; FIT_2 { global: nswer; } FIT_1;\n")
        pkg.run(["cc","-shared","-nostdlib","-fPIC","-Wl,--build-id=none,-soname,libversion.so",
                 "-Wl,--version-script=versions,-rpath,"+pkg.OLD,"provider.c","-o","libversion.so"],home)
    shutil.copytree(work/"new", work/"other")
    pkg.run(["cc","-shared","-nostdlib","-fPIC","-Wl,--build-id=none,-rpath,"+pkg.OLD,"main.c",
             "-Loriginal-long-provider","-lversion","-o","version-need.so"],work)

    def value(file, fc):
        return pkg.run([sys.executable,"-B","-c",
                        "import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]); print(getattr(lib,sys.argv[2])())",
                        file, fc],work).stdout.strip()

    def version_values(file):
        probe = """
import ctypes as c, sys
h = c.CDLL(sys.argv[1])
lookup = c.CDLL(None).dlvsym
lookup.argtypes = [c.c_void_p, c.c_char_p, c.c_char_p]
lookup.restype = c.c_void_p
for name, tag in [(b'answer', b'FIT_1'), (b'nswer', b'FIT_2'), (b'answer', b'FIT_2')]:
    addr = lookup(h._handle, name, tag)
    print(c.CFUNCTYPE(c.c_int)(addr)() if addr else 'missing')
"""
        return pkg.run([sys.executable, "-B", "-c", probe,file], work).stdout.strip()

    for name, directory, func, old, new in (
        ("leading.so","new","bound",17,29),("directory.so","other","bound",17,29),
        ("stripped.so","new","bound",17,29),("suffix.so","new","bound",41,43),
        ("version-need.so","new","bound",17,29),("original-long-provider/libversion.so","new","answer",17,17)):
        src=work/name
        request="$ORIGIN/"+directory
        assert value(src,func)==str(old).encode()
        cert=subprocess.run(["lean","-j1","--run","GeneralCheck.lean",request,src],cwd=stage,env=env,
                            check=True,capture_output=True).stdout.decode().strip()
        assert cert.startswith("[true, true, false]"), (name,cert)
        if "version" in name:
            name_type = "VERDEF" if func=="answer" else "VERNEED"
            assert name_type in pkg.run(["readelf","-W","-d",src],work).stdout.decode()
        results=[]
        for tool in (baseline,candidate):
            out=work/"out.so"
            r=pkg.run([tool,"--print-rpath","--set-rpath",request,"--output",out,src],work)
            assert r.stdout==(pkg.OLD+"\n").encode() and not r.stderr
            assert value(out,func)==str(new).encode()
            if name in ("leading.so","stripped.so","suffix.so","directory.so"):
                assert value(out,"runtime_byte")==value(src,"runtime_byte")
            if func == "answer":
                assert version_values(src) == version_values(out) == b"17\n41\nmissing"
            results.append(out.read_bytes())
        assert results[0]==results[1]
        print(name,cert,"loader",old,new)


if __name__ == "__main__":
    import tempfile
    with tempfile.TemporaryDirectory(prefix="patchelf-numeric-cases-") as tmp:
        check(Path(tmp), *(Path(arg).resolve() for arg in sys.argv[1:]))
