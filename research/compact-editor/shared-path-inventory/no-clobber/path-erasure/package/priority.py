"""Compare public path-operation priority and printing on an upstream-cached Nix libpng."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

cpp, editor, library = map(lambda s: Path(s).resolve(), sys.argv[1:])
env = {k: v for k, v in os.environ.items() if not k.startswith("LD_") and k != "PATCHELF_DEBUG"}
env["LC_ALL"] = "C"


def run(*args):
    return subprocess.run(args, env=env, capture_output=True, check=True).stdout


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


with tempfile.TemporaryDirectory() as td:
    w = Path(td)
    cached, out = w / "cached", w / "out"
    run(cpp, "--build-resolution-cache", "--output", cached, library)
    old = run(cpp, "--print-rpath", cached)
    dirs = old.decode().strip().split(":")
    keep, = (p for p in dirs if "glibc-" in p and Path(p, "libc.so.6").is_file())
    for label, tool in (("cpp", cpp), ("lean", editor)):
        for operation in ("--shrink-rpath", "--remove-rpath"):
            for mode in ("--build-resolution-cache", "--force-rpath"):
                args = ["--no-clobber-old-sections", "--allowed-rpath-prefixes", keep, operation, mode]
                outputs = set()
                for extra in ([], ["--set-rpath", "/ignored"], ["--add-rpath", "/unused"]):
                    lower = ["--remove-rpath"] if operation == "--shrink-rpath" and extra else []
                    for printing in (False, True):
                        flags = ["--print-rpath"] if printing else []
                        out.write_bytes(b"destination sentinel")
                        assert run(tool, *flags, *args, *lower, *extra, "--output", out, cached) == (old if printing else b"")
                        tags = re.findall(r"\((RPATH|RUNPATH)\).*?\[(.*?)\]", run("readelf", "-dW", out).decode())
                        expected = [("RPATH" if mode == "--force-rpath" else "RUNPATH", keep)] if operation == "--shrink-rpath" else []
                        assert tags == expected
                        assert run(tool, "--print-rpath", out).rstrip(b"\n").decode() == (keep if expected else "")
                        outputs.add(digest(out))
                assert len(outputs) == 1
                print(label, digest(tool), operation, mode, outputs.pop())
