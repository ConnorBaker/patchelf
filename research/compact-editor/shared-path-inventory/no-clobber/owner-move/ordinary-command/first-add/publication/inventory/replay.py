"""On Debian arm64 run as an ordinary owner. Pass CPP and one or more Lean editors."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

LIB = Path("/usr/lib/aarch64-linux-gnu/libbz2.so.1.0.4")
TRUE = Path("/usr/bin/true")
T = 1600000000000000000


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(directory, tool, source, argv, mode):
    file, trace = directory / "subject", directory / "trace"
    file.unlink(missing_ok=True)
    shutil.copy(source, file)
    file.chmod(mode)
    os.utime(file, ns=(T, T))
    result = subprocess.run(["strace", "-f", "-qq", "-y", "-e", "trace=openat,write,pwrite64,ftruncate",
                             "-o", trace, tool, *argv, file], capture_output=True)
    syscalls = [line for line in trace.read_text().splitlines() if str(file) in line]
    opened = [line for line in syscalls if re.search(r"O_(WRONLY|RDWR|TRUNC)", line)]
    writes = [int(line.rsplit(" = ", 1)[1]) for line in syscalls if re.search(r"(p?write(64)?)\(\d+<", line)]
    dynamic = subprocess.check_output(["readelf", "-dW", file], text=True, env={**os.environ, "LC_ALL": "C"})
    needed = re.findall(r"\(NEEDED\).*?\[(.*?)\]", dynamic)
    if source == LIB:
        guest = subprocess.check_output([sys.executable, "-c", "import ctypes,sys; "
            "f=ctypes.CDLL(sys.argv[1]).BZ2_bzlibVersion; f.restype=ctypes.c_char_p; print(f().decode())", file])
        assert guest == b"1.0.8, 13-Jul-2019\n"
    else:
        guest = subprocess.check_output([file])
    return dict(rc=result.returncode, same=file.read_bytes() == source.read_bytes(),
                mtime=file.stat().st_mtime_ns != T, write_open=len(opened), writes=writes,
                denied=any("EACCES" in line for line in opened), sha256=digest(file), bytes=file.stat().st_size,
                guest=guest.decode().strip(), needed=needed, stdout=result.stdout.decode(), stderr=result.stderr.decode())


def main():
    assert os.geteuid() != 0, "The write-permission control needs an unprivileged owner."
    with tempfile.TemporaryDirectory() as temp:
        directory = Path(temp)
        for stem, name in [("hit", "BZ2_bzlibVersion"), ("miss", "absent_symbol")]:
            (directory / stem).write_text(f"{name} {name}\n")
        cases = [
            ("cancel-first", LIB, ["--remove-needed", "libc.so.6", "--add-needed", "libc.so.6"]),
            ("move-second", LIB, ["--remove-needed", "ld-linux-aarch64.so.1", "--add-needed", "ld-linux-aarch64.so.1"]),
            ("rename-hit", LIB, ["--rename-dynamic-symbols", directory / "hit"]),
            ("rename-miss", LIB, ["--rename-dynamic-symbols", directory / "miss"]),
            ("clear-miss", LIB, ["--clear-symbol-version", "absent_symbol"]),
            ("replace-identity", LIB, ["--replace-needed", "libc.so.6", "libc.so.6"]),
            ("remove-miss", LIB, ["--remove-needed", "missing.so"]),
            ("soname-identity", LIB, ["--set-soname", "libbz2.so.1.0"]),
            ("stack-identity", TRUE, ["--clear-execstack"]),
            ("debug-present", TRUE, ["--add-debug-tag"]),
            ("interp-identity", TRUE, ["--set-interpreter", "/lib/ld-linux-aarch64.so.1"]),
        ]
        out = dict(inputs={str(path): digest(path) for path in (LIB, TRUE)}, tools={})
        for arg in sys.argv[1:]:
            tool = Path(arg).resolve()
            rows = out["tools"][digest(tool)] = {}
            for name, source, flags in cases:
                modes = [0o755, 0o555] if name in ("cancel-first", "rename-hit", "clear-miss") else [0o755]
                for mode in modes:
                    rows[f"{name}/{mode:o}"] = run(directory, tool, source, flags, mode)
        print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
