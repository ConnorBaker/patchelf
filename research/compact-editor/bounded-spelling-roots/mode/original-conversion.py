"""Check the original binding, the ordinary SET result and a subsequent SET."""
import argparse
import hashlib
from itertools import product
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
THEORY = ROOT/"theory"
EDITOR = THEORY/".lake/build/bin/patchelf-theory"
FIXTURE = runpy.run_path(str(HERE/"mapped-note.py"))
MODE = runpy.run_path(str(HERE/"replay.py"))


def run(*args, **kwargs):
    return subprocess.run(args, capture_output=True, check=True, **kwargs).stdout


def exercise(work, expect_created):
    libpath = run("lake","env","printenv","LEAN_PATH",cwd=THEORY).decode().strip()
    env = dict(os.environ, LEAN_PATH=f"{work}{os.pathsep}{libpath}")
    for module, source in [
        ("StableRoles",ROOT/"research/denotation/tests/StableRoles.lean"),
        ("OriginalFittingSource",HERE.parent/"OriginalFittingSource.lean"),
        ("OriginalFitting",HERE.parent/"OriginalFitting.lean"),
        ("ConversionBinding",HERE.parent/"ConversionBinding.lean"),
    ]:
        run("lean","-o",work/(module+".olean"),source,cwd=ROOT,env=env)
    run("leanchecker","--fresh","ConversionBinding",cwd=work,env=env)
    def inspect(label, src, name):
        e = dict(env, ELF_CONVERSION_SOURCE=str(src), ELF_CONVERSION_NAME=os.fsdecode(name))
        result = run("lean",HERE/"ConversionGates.lean",cwd=ROOT,env=e).decode().strip()
        print(label,hashlib.sha256(src.read_bytes()).hexdigest(),result,flush=True)
        return result
    def tag(label, src, name):
        result = inspect(label,src,name)
        assert result == ("true true input false false false" if label == "tag" else "true true input true true true")
    MODE["library"](work,probe=tag)
    assert inspect("Conda zstd",MODE["PREFIX"]/"bin/zstd","$ORIGIN/p") == "true true input true true true"
    for folder, value in [("NopeX",31),("NixOS",79),("Other",79)]:
        dest = work/folder
        dest.mkdir()
        version = work/"dep.ver"
        version.write_text("V1 { global: dep; local: *; };\n")
        run("cc","-shared","-fPIC","-nostdlib","-Wl,-soname,libdep.so",
            "-Wl,--version-script="+str(version),"-x","c","-","-o",dest/"libdep.so",
            input=f"int dep(void){{return {value};}}".encode())
    def call(file):
        guest = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())"
        return int(run(sys.executable,"-c",guest,file,cwd=work,env={"PATH":os.defpath,"LC_ALL":"C"}))
    for mode, src in FIXTURE["sources"](work).items():
        result = inspect(mode,src,"NixOS")
        if mode == "nomap":
            assert result == "true true input true true true"
        elif expect_created:
            assert result == "true true true support refused"
        else:
            assert result == "true true enrollment refused", result
        before = FIXTURE["read_note"](src)
        assert call(src) == 65
        if mode == "overlap":
            assert before == (FIXTURE["TYPE"],b"NopeX\0",b"aa\0\0")
        for name,force in product(("NixOS","Other"),(False,True)):
            dest = work/f"{mode}-{name}-{force}.so"
            opts = ["--force-rpath"] if force else []
            run(EDITOR,*opts,"--set-rpath",name,"--output",dest,src)
            assert call(dest) == 113 and MODE["paths"](dest) == [(b"RPATH" if force else b"RUNPATH",name.encode())]
            after = FIXTURE["read_note"](dest)
            created = after == (FIXTURE["TYPE"],b"NixOS\0",b"aa\0\0")
            changed_owner = expect_created and force and mode == "overlap"
            assert created == (changed_owner and name == "NixOS")
            assert after == ((before[0],name.encode()+b"\0",before[2]) if changed_owner else before)
            restored = work/"restored.so"
            restored.write_bytes(b"previous publication")
            again = subprocess.run([EDITOR,*opts,"--set-rpath","NopeX","--output",restored,dest],capture_output=True)
            assert again.returncode == int(created)
            if created:
                assert restored.read_bytes() == b"previous publication"
            else:
                assert call(restored) == 65
            print(mode,name,"forced" if force else "default","calls 65 -> 113, second SET",again.returncode,"cache created",created)
    print("editor",hashlib.sha256(EDITOR.read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expect-old-cache-creation",action="store_true",
                        help="verify the pre-repair same-mode product, which created a mapped cache")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-original-conversion-") as dirname:
        exercise(Path(dirname),args.expect_old_cache_creation)
