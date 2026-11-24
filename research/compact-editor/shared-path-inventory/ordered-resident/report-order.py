"""Compare SONAME printing and in-place publication on a real Nix library."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

editor = Path(sys.argv[1]).resolve()
source = Path("/nix/store/3v2w5hdrpzwx3w8svda35lyrq9jwqbc8-zlib-1.3.2/lib/libz.so.1.3.2")
env = {k: v for k, v in os.environ.items() if k != "PATCHELF_DEBUG"}
env["LC_ALL"] = "C"
before = source.read_bytes()
published = None
with tempfile.TemporaryDirectory() as folder:
    target = Path(folder) / "libz.so"
    for mode in ["bare", "pipe", "buffered-full", "unbuffered-full"]:
        target.write_bytes(before)
        args = ["stdbuf", "-o0"] if mode == "unbuffered-full" else []
        args.append(editor)
        if mode != "bare":
            args.append("--print-soname")
        args.extend(["--set-soname", "zlibVersion", target])
        with open("/dev/full", "wb", buffering=0) as full:
            stdout = full if mode.endswith("-full") else subprocess.PIPE
            result = subprocess.run(args, stdout=stdout, stderr=subprocess.PIPE, env=env)
        data = target.read_bytes()
        name = subprocess.check_output([editor, "--print-soname", target], env=env)
        print(mode, result.returncode, repr(result.stdout), repr(result.stderr),
              hashlib.sha256(data).hexdigest(), repr(name))
        if mode == "unbuffered-full":
            assert result.returncode == 1 and b"28" in result.stderr
            assert data == before and name == b"libz.so.1\n"
        else:
            assert result.returncode == 0 and result.stderr == b""
            assert result.stdout == {"bare": b"", "pipe": b"libz.so.1\n", "buffered-full": None}[mode]
            assert data != before and name == b"zlibVersion\n"
            if published is None:
                published = data
            assert data == published
