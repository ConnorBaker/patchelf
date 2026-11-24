"""Compare the upstream, pre-change and joined editors on a single pipe with two ELF consumers."""

import array
import fcntl
import hashlib
import subprocess
import sys
import tempfile
import termios
import time
from pathlib import Path


def run(*args, **kw):
    return subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **kw)


def digest(body):
    return hashlib.sha256(body).hexdigest()


def lookup(file):
    return run(
        sys.executable,
        "-c",
        'import ctypes,sys; h=ctypes.CDLL(sys.argv[1]); print([getattr(h,n)() if hasattr(h,n) else None for n in ("old_api","new_api")])',
        file,
        check=True,
    ).stdout.strip()


def wait_for_pipe_or_exit(child):
    deadline = time.monotonic() + 8
    while time.monotonic() < deadline:
        if child.poll() is not None:
            return "finished with writer open"
        pending = array.array("i", [0])
        fcntl.ioctl(child.stdin.fileno(), termios.FIONREAD, pending, True)
        try:
            waits = [
                p.read_text().strip()
                for p in Path(f"/proc/{child.pid}/task").glob("*/wchan")
            ]
        except FileNotFoundError:
            continue
        if pending[0] == 0 and any("pipe_read" in name for name in waits):
            return "blocked on drained pipe"
        time.sleep(0.01)
    raise RuntimeError(f"could not observe process exit or a blocked read: {waits}")


def tools(argv):
    for tag, tool in zip(("upstream", "previous", "joined"), argv, strict=True):
        yield tag, Path(tool).resolve()


with tempfile.TemporaryDirectory() as work:
    p = Path(work)
    obj = p / "plugin.so"
    result = p / "changed.so"
    run(
        "cc",
        "-shared",
        "-fPIC",
        "-nostdlib",
        "-Wl,--hash-style=both,--spare-dynamic-tags=5,-rpath,$ORIGIN/original",
        "-o",
        obj,
        "-xc",
        "-",
        input=b"int old_api(void){return 73;}",
        check=True,
    )
    assert lookup(obj) == b"[73, None]"
    data = b"old_api new_api\n"
    for tag, tool in tools(sys.argv[1:]):
        for keep in ([], ["--no-clobber-old-sections"]):
            for order in ("path-first", "map-first"):
                path = ["--set-rpath", "@/dev/stdin"]
                rename = ["--rename-dynamic-symbols", "/dev/stdin"]
                changes = path + rename if order == "path-first" else rename + path
                seen = []
                for query in ([], ["--print-rpath"]):
                    result.write_bytes(b"hold")
                    e = run(
                        tool,
                        *keep,
                        *query,
                        *changes,
                        "--output",
                        result,
                        obj,
                        input=data,
                        timeout=10,
                    )
                    file = result.read_bytes()
                    if not e.returncode:
                        path_result = run(
                            tool, "--print-rpath", result, check=True
                        ).stdout
                        observed = (path_result, lookup(result))
                    else:
                        assert file == b"hold"
                        observed = None
                    assert e.stdout == (b"$ORIGIN/original\n" if query else b"")
                    seen.append((e.returncode, digest(file), observed))
                assert seen[0] == seen[1]
                print(tag, keep, order, seen[0], flush=True)
                if tag == "previous" and order == "path-first":
                    assert seen[0][2] == (data + b"\n", b"[73, None]")
                elif tag == "previous" and keep:
                    assert seen[0][0] == 1 and seen[0][2] is None
                else:
                    assert seen[0][2] == (b"\n", b"[None, 73]")
        child = subprocess.Popen(
            [tool, "--rename-dynamic-symbols", "/dev/stdin", "--output", result, obj],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        try:
            child.stdin.write(data + b"\n")
            child.stdin.flush()
            state = wait_for_pipe_or_exit(child)
            assert (tag == "upstream") == (state == "finished with writer open")
            child.stdin.close()
            ret = child.wait(timeout=5)
            assert ret == 0 and lookup(result) == b"[None, 73]"
            print(tag, state, flush=True)
        finally:
            child.stdin.close()
            if child.poll() is None:
                child.kill()
            child.wait()
