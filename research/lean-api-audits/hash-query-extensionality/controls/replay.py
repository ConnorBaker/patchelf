"""Rebuild only the research hash readers and controls. See README for inputs."""
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
project, mathlib, lean = (Path(arg).resolve() for arg in sys.argv[1:])
sources = json.loads((here / "sources.json").read_text())
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as work:
    w = Path(work)
    lib = w / "lib"
    lib.mkdir()
    imports = [lib, mathlib / ".lake/build/lib/lean",
               *sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,imports)))
    def run(args, check=True):
        return subprocess.run(args, cwd=w, env=env, check=check, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    for rel, sha in sources.items():
        src = project / rel
        assert digest(src) == sha, src
        run([lean,"-R",src.parent,"-o",lib/(src.stem+".olean"),src])
    run([lean,"-DmaxHeartbeats=200000","-DwarningAsError=true",
         "-R",here,here/"Malformed.lean"])
    native = platform.system() == "Linux" and platform.machine() == "aarch64"
    assert native, "native replay requires AArch64 Linux with glibc and GNU ld"
    result = {}
    for has_path in [False,True]:
        dso = w / "libtwo.so"
        cmd = ["cc","-fPIC","-shared","-nostdlib","-Wl,--build-id=none,--hash-style=both,-soname,libtwo.so",
               "-Wl,--version-script="+str(here/"versions.map")]
        if has_path:
            cmd += ["-Wl,-rpath,$ORIGIN"]
        run([*cmd,"-o",dso,here/"exports.c"])
        native_result = json.loads(run([sys.executable,here/"native.py",dso]).stdout)
        query = run([lean,"--run",here/"Report.lean",dso], check=False)
        lines = query.stdout.strip().splitlines()
        if has_path:
            assert query.returncode == 0
            assert lines == (here/"queries.txt").read_text().splitlines(), lines
        else:
            assert query.returncode and lines == ["uncaught exception: missing or duplicate dynamic tag 29"]
        result[str(has_path)] = dict(sha256=digest(dso),native=native_result,queries=lines)
    print(json.dumps(result,indent=2))
