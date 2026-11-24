"""Exercise an existing resolution descriptor in both provider states."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

tool, main, foo = (Path(arg).resolve() for arg in sys.argv[1:])
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"],
                                   cwd=Path(__file__).parent, text=True).strip())
with TemporaryDirectory(prefix="elf-deferred-") as tmp:
    work = Path(tmp)
    lib = work / "lib"
    lib.mkdir()
    provider = lib / "libfoo.so"
    shutil.copy2(foo, provider)
    env = dict(os.environ, LD_LIBRARY_PATH=str(work / "transitive"))
    (work / "transitive").mkdir()
    subprocess.run(["cc", "-fPIC", "-shared", "-o", work / "transitive/libbar.so", repo / "tests/bar.c"],
                   check=True)
    target = work / "pkg"
    def edit(*opts):
        p = subprocess.run([tool, *opts], cwd=work, capture_output=True, check=True)
        assert not p.stdout and not p.stderr
    edit("--set-rpath", "$ORIGIN/lib", "--output", target, main)
    edit("--build-resolution-cache", target)
    before, mtime = target.read_bytes(), target.stat().st_mtime_ns
    for present in [True, False]:
        if not present:
            provider.rename(lib / "hidden")
        p = subprocess.run([target], env=env, capture_output=True)
        assert (p.returncode == 46 and b"Result is 46" in p.stdout) if present else (
            p.returncode == 127 and b"libfoo.so" in p.stderr)
        edit("--build-resolution-cache", target)
        assert before == target.read_bytes() and mtime == target.stat().st_mtime_ns
        print(f"provider={present} guest={p.returncode} editor=0 mtime=unchanged "
              f"bytes={len(before)} sha256={hashlib.sha256(before).hexdigest()}")
