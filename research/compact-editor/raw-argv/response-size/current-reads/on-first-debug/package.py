"""Compare regular/source acquisition at the public first DEBUG command on a moved GNU package."""

import hashlib
import importlib.util
import json
import os
import struct
import subprocess
import sys
from pathlib import Path

case, sources, *native = map(Path, sys.argv[1:])
tools = dict(zip(("upstream", "original", "candidate"), native, strict=True))
case.mkdir()
env = dict(os.environ, LC_ALL="C")
for k in ("LD_LIBRARY_PATH", "LD_PRELOAD", "LD_AUDIT", "PATCHELF_DEBUG"):
    env.pop(k, None)
spec = importlib.util.spec_from_file_location("debug_move", sources / "tests/debug_move.py")
debug_move = importlib.util.module_from_spec(spec)
spec.loader.exec_module(debug_move)


def run(*args, **opts):
    return subprocess.run(args, capture_output=True, env=env, timeout=10, **opts)


def build(src, out, *opts):
    got = run("cc", "-fuse-ld=bfd", *opts, "-x", "c", "-", "-o", out, input=src)
    assert got.returncode == 0, got.stderr


def digest(b):
    return hashlib.sha256(b).hexdigest()


def rows(path):
    b = path.read_bytes()
    (pos,) = struct.unpack_from("<Q", b, 32)
    stride, count = struct.unpack_from("<HH", b, 54)
    for i in range(count):
        tag, _, off, _, _, size, _, _ = struct.unpack_from("<II6Q", b, pos + stride * i)
        if tag == 2:
            return off, list(struct.iter_unpack("<QQ", b[off : off + size]))
    raise AssertionError("missing PT_DYNAMIC")


def observe(runner, path):
    _, table = rows(path)
    strtab = next(v for tag, v in table if tag == 5)
    return run(runner, path, str(strtab))


def from_pipe(payload, tool, *argv):
    read_fd, write_fd = os.pipe()
    os.write(write_fd, payload)
    os.close(write_fd)
    with os.fdopen(read_fd, "rb", buffering=0) as input_file:
        ans = run(tool, *argv, stdin=input_file)
        return ans, input_file.read()


root = case / "package"
root.mkdir()
old = root / "old"
old.mkdir()
fresh = root / os.fsdecode(b"ne\xff")
fresh.mkdir()
for directory in (old, fresh):
    build(
        b"int value(void){ return 73; }",
        directory / "provider.so",
        "-shared",
        "-fPIC",
        "-nostdlib",
        "-Wl,-soname,provider.so",
    )
runner = case / "reader"
build(debug_move.OBSERVER.encode(), runner, "-ldl")
source = root / os.fsdecode(b"original-\xfe.so")
# Place the provider argument after the compiled C input at link time.
body = b"extern int value(void); int call(void){return value();}"
ans = run(
    "cc",
    "-fuse-ld=bfd",
    "-shared",
    "-nostdlib",
    "-fPIC",
    "-Wl,-z,norelro,-z,separate-code,--spare-dynamic-tags=0,-z,now,-rpath,$ORIGIN/old",
    "-x",
    "c",
    "-",
    "-x",
    "none",
    "-L" + str(old),
    "-l:provider.so",
    "-o",
    source,
    input=body,
)
assert ans.returncode == 0, ans.stderr
start, table = rows(source)
assert [tag for tag, _ in table].index(0) == len(table) - 1
assert 21 not in [tag for tag, _ in table] and observe(runner, source).stdout == b"-1 1 1\n"
operand = case / os.fsdecode(b"operand-\xff")
wanted = b"$ORIGIN/ne\xff"
operand.write_bytes(wanted)
report = {"input": digest(source.read_bytes()), "source_dynamic": start, "tools": {}, "checks": {}}
pending = []
for label, tool in tools.items():
    report["tools"][label] = digest(tool.read_bytes())
    results = {}
    for kind in ("regular", "pipe"):
        out = root / (label + "-" + kind + ".so")
        args = [
            "--print-rpath",
            "--set-rpath",
            b"@" + os.fsencode(operand) if kind == "regular" else "@/dev/stdin",
            "--add-debug-tag",
            "--output",
            out,
            source,
        ]
        if kind == "pipe":
            action, left = from_pipe(wanted, tool, *args)
        else:
            action, left = run(tool, *args), b""
        assert action.returncode == 0 and action.stdout == b"$ORIGIN/old\n" and not action.stderr, (
            label,
            kind,
            action.stderr,
        )
        expected = wanted if kind == "regular" or label == "original" else b""
        assert left == (wanted if kind == "pipe" and label != "original" else b"")
        assert (
            run(tool, "--print-rpath", out).stdout == expected + b"\n"
            and run(tool, "--print-needed", out).stdout == b"provider.so\n"
        )
        off, active = rows(out)
        tags = [tag for tag, _ in active]
        index = tags.index(0)
        assert tags[:index].count(21) == 1 and tags.index(21) < index and off != start, (
            label,
            kind,
            start,
            off,
        )
        pending.append((label, kind, out.name, bool(expected)))
        results[kind] = dict(
            bytes=digest(out.read_bytes()),
            dynamic=off,
            active=index,
            printed=action.stdout.hex(),
            fresh_path=expected.hex(),
            remaining=left.hex(),
        )
    # No valued argument in this command: recognize the positional input acquisition separately.
    small = case / "minimal.so"
    build(
        b"int bare(void){return 31;}",
        small,
        "-shared",
        "-fPIC",
        "-nostdlib",
        "-Wl,--build-id=none,-z,max-page-size=4096,-z,noseparate-code",
    )
    dest = case / "output"
    dest.write_bytes(b"keep")
    with small.open("rb") as f:
        regular = run(tool, "--set-os-abi", "FreeBSD", "--output", dest, "/dev/stdin", stdin=f)
    expected = bytearray(small.read_bytes())
    expected[7] = 9
    assert regular.returncode == 0 and dest.read_bytes() == expected
    action, remaining = from_pipe(small.read_bytes(), tool, "--set-os-abi", "FreeBSD", "/dev/stdin")
    sized = label != "original"
    assert action.returncode == int(sized) and remaining == (small.read_bytes() if sized else expected)
    assert action.stderr == (b"patchelf: missing ELF header\n" if sized else b"")
    results["positional"] = dict(
        regular=digest(bytes(expected)),
        pipe_status=action.returncode,
        pipe_bytes=digest(remaining),
        pipe_stderr=action.stderr.decode(),
    )
    report["checks"][label] = results
# The remaining provider must be the newly selected byte pathname after moving the package.
moved = case / "moved"
root.rename(moved)
(moved / "old" / "provider.so").unlink()
for label, kind, name, working in pending:
    call = observe(runner, moved / name)
    assert (call.returncode, call.stdout) == ((0, b"0 1 1\n") if working else (2, b"")), (label, kind, call)
    report["checks"][label][kind]["after_move"] = [call.returncode, call.stdout.decode()]
(moved / fresh.name / "provider.so").unlink()
for label, kind, name, _ in pending:
    assert observe(runner, moved / name).returncode == 2
report["provider_withdrawn"] = True
# For regular input this source change must keep the complete emitted product byte-identical.
assert report["checks"]["original"]["regular"] == report["checks"]["candidate"]["regular"]
print(json.dumps(report, indent=2))
