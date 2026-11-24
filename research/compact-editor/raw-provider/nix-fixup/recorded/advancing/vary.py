"""On Debian arm64, change one regular provider between two actual opens."""
import ctypes
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from pathlib import Path

work, tool = map(Path, sys.argv[1:])
root = work / "changing"
first, later, dead = (root / name for name in ("first", "later", "dead"))
first.mkdir(parents=True, exist_ok=True)
later.mkdir(exist_ok=True)
name = "libbz2.so.1.0"
provider = Path("/usr/lib/aarch64-linux-gnu") / name
for directory in (first, later):
    (directory / name).unlink(missing_ok=True)
(later / name).symlink_to(provider)

file = root / "bzip"
shutil.copy("/usr/bin/bzip2", file)


def edit(*args):
    return subprocess.check_output([tool, *args, file])


edit("--add-needed", name)
needed = os.fsdecode(edit("--print-needed")).splitlines()
assert needed == [name, name, "libc.so.6", "ld-linux-aarch64.so.1"]
edit("--set-rpath", b":".join(map(os.fsencode, (first, later, dead))))
shutil.copyfile(file, root / "source")
wrong = bytearray(provider.read_bytes()[:52])
wrong[18:20] = b"\x03\x00"
(first / name).write_bytes(wrong)

libc = ctypes.CDLL(None, use_errno=True)
watch = libc.inotify_init1(os.O_CLOEXEC)
assert watch >= 0 and libc.inotify_add_watch(watch, os.fsencode(first / name), 0x20) >= 0
trace = root / "trace"
with subprocess.Popen(["strace", "-f", "-qq", "-s", "4096", "-e", "trace=%file", "-e",
                       "inject=openat:delay_exit=20ms", "-o", trace, tool, "--shrink-rpath", file]) as proc:
    import select
    try:
        assert select.select([watch], [], [], 10)[0] and os.read(watch, 4096)
        # The first file descriptor still points to the original wrong-machine header.
        (first / "replacement").symlink_to(provider)
        os.replace(first / "replacement", first / name)
        assert proc.wait(timeout=10) == 0
    finally:
        os.close(watch)
        if proc.poll() is None:
            proc.kill()

calls = []
for line in trace.read_text().splitlines():
    m = re.search(r'(openat|newfstatat|statx|fstatat64)\([^,]+, "([^"]+)"', line)
    if m and m[2].startswith(str(root) + "/") and Path(m[2]).name in needed:
        calls.append((m[1], Path(m[2])))
stats = [path for op, path in calls if op != "openat"]
opens = [path for op, path in calls if op == "openat"]
classifications = stats or opens
assert classifications == ([first / n for n in needed] + [later / n for n in needed[1:]]
                           + [dead / n for n in needed[2:]])
assert opens == classifications or opens == [first / name, first / name, later / name]
assert edit("--print-rpath") == os.fsencode(first) + b":" + os.fsencode(later) + b"\n"
payload = b"changed names\n" * 200
packed = subprocess.check_output([file, "-c"], input=payload)
assert subprocess.check_output([file, "-dc"], input=packed) == payload
print([str(path.relative_to(root)) for path in classifications], Counter(op for op, _ in calls))
print("RUNPATH first:later,", len(payload), "bytes recovered")
