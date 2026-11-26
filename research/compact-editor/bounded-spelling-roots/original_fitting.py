"""Run the original-only source certificate and the relocated versioned package."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
THEORY = ROOT / "theory"
LIB = ROOT / "research/denotation/tests/StableRoles.lean"


def run(*args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, text=True, **kwargs).stdout


def exercise(tmp):
    env = dict(os.environ)
    env["LEAN_PATH"] = str(tmp) + os.pathsep + run("lake", "env", "printenv", "LEAN_PATH", cwd=THEORY).strip()
    run("lean", "-o", tmp / "StableRoles.olean", LIB, env=env, cwd=ROOT)
    run("lean", "-o", tmp / "OriginalFittingSource.olean", HERE / "OriginalFittingSource.lean", env=env, cwd=ROOT)
    shared = (ROOT / "research/design-audit/architecture-reassessment/shared-format-construction/"
              "actual-run-bridge/owner-view-fixtures/null-row-zero/source.so")
    run("lean", "--run", HERE / "OriginalFittingControl.lean", shared, "$ORIGIN/new", env=env, cwd=ROOT)
    for folder, value in [("original", 31), ("z", 79)]:
        lib = tmp / folder
        lib.mkdir()
        version = lib / "version.map"
        version.write_text("PACKAGE_1 { global: answer; };\n")
        run("cc", "-shared", "-fPIC", "-nostdlib", "-Wl,-soname,libdep.so", "-Wl,--version-script=" + str(version),
            "-x", "c", "-", "-o", lib / "libdep.so", input=f"int answer(void){{return {value};}}")
        run("cc", "-shared", "-fPIC", "-nostdlib", "-Wl,-soname,libextra.so", "-x", "c", "-",
            "-o", lib / "libextra.so", input="int extra(void){return 2;}")
    src, out = tmp / "requester.so", tmp / "edited.so"
    run("cc", "-shared", "-fPIC", "-nostdlib", "-Wl,-soname,kept.so", "-Wl,-rpath,$ORIGIN/original", "-x", "c", "-",
        "-L" + str(tmp / "original"), "-ldep", "-lextra", "-o", src,
        input="extern int answer(void), extra(void); int call(void){return answer()+extra();}")
    run("lean", "--run", HERE / "OriginalFitting.lean", src, "$ORIGIN/z", out, cwd=THEORY, env=env)
    public = tmp / "public.so"
    run(THEORY / ".lake/build/bin/patchelf-theory", "--set-rpath", "$ORIGIN/z", "--output", public, src)
    assert out.read_bytes() == public.read_bytes()
    def inspect(path):
        rows = run("readelf", "-dW", path)
        needed = re.findall(r"\(NEEDED\).*?\[(.*?)\]", rows)
        soname, = re.findall(r"\(SONAME\).*?\[(.*?)\]", rows)
        pathstr, = re.findall(r"\(RUNPATH\).*?\[(.*?)\]", rows)
        assert "answer@PACKAGE_1" in run("readelf", "--dyn-syms", "-W", path)
        assert re.search(r"File: libdep.so.*\n.*Name: PACKAGE_1",run("readelf", "-VW", path))
        guest = run(sys.executable, "-c", "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())", path,
                    env={"LC_ALL": "C", "PATH": os.defpath}).strip()
        return dict(needed=needed, soname=soname, runpath=pathstr, guest=int(guest))
    before, after = inspect(src), inspect(out)
    assert before == dict(needed=["libdep.so","libextra.so"], soname="kept.so", runpath="$ORIGIN/original", guest=33)
    assert after == dict(needed=before["needed"], soname="kept.so", runpath="$ORIGIN/z", guest=81)
    return {"original": before, "derived": after}


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-original-certificate-") as folder:
        print(json.dumps(exercise(Path(folder)), indent=2))
