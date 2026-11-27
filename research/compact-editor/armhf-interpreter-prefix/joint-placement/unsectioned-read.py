"""Compile and run AArch64 clients of original mapped bytes without section ownership."""
import argparse
import hashlib
import os
import platform
import resource
import signal
import struct
import subprocess
import tempfile
from pathlib import Path

PATHNAME = "/foo:/bar:/xxxxxxxxxxxxxxx"
PROGRAM = """extern int puts(const char *);
int main(void) { puts("ready"); return 42; }
"""
DATA = """extern int puts(const char *);
int main(int argc, char **argv) {
  puts("ready");
  if (argc == 2) return 42;
  return *(volatile const unsigned char *)0x400041;
}
"""


def unpack(pattern, data, at):
    return struct.unpack_from("<" + pattern, data, at)


def put(pattern, data, at, *values):
    struct.pack_into("<" + pattern, data, at, *values)


def prepare(executable):
    """Move PHT and PT_INTERP together, including the allocated .interp section symbol."""
    data = bytearray(executable.read_bytes())
    ph, sh = unpack("QQ", data, 32)
    phent, nph, shent, nsh = unpack("HHHH", data, 54)
    assert data[4:6] == bytes([2, 1]) and (phent, shent) == (56, 64)
    rows = [list(unpack("II6Q", data, ph + phent*i)) for i in range(nph)]
    interp = next(r for r in rows if r[0] == 3)
    old_va, old_pos = interp[3], interp[2]
    pathname = data[old_pos:old_pos + interp[5]]
    dst = (len(data) + 4095) // 4096 * 4096
    va = 0x410000 + dst
    size = phent * (nph + 1)
    sections = [unpack("II4QIIQQ", data, sh + shent*i) for i in range(nsh)]
    sec = next(i for i, s in enumerate(sections) if s[1] == 1 and s[3:5] == (old_va, old_pos))
    put("QQ", data, sh + shent*sec + 16, va + size, dst + size)
    for s in sections:
        if s[1] == 2:
            for sym in range(s[4], s[4]+s[5], s[9]):
                if data[sym+4] & 15 == 3 and unpack("H", data, sym+6) == (sec,):
                    put("Q", data, sym+8, va + size)
    # Make the distinct zero-tail placement unavailable at each old read-only LOAD.
    for r in rows:
        if r[0] == 1 and r[1] & 6 == 4:
            end = r[2]+r[5]
            assert end < len(data)
            assert not any(s[1] != 8 and s[4] <= end < s[4]+s[5] for s in sections)
            data[end] = 0xaa
    first = next(r for r in rows if r[0] == 6)
    first[2:7] = [dst, va, va, size, size]
    interp[2:5] = [dst + size, va + size, va + size]
    rows.append([1, 4, dst, va, va, size + len(pathname), size + len(pathname), 4096])
    put("Q", data, 32, dst)
    put("H", data, 56, len(rows))
    return data + bytes(dst-len(data)) + b"".join(struct.pack("<II6Q", *r) for r in rows) + pathname


def pool_bounds(data):
    sh, = unpack("Q", data, 40)
    entsize, count = unpack("HH", data, 58)
    sections = [unpack("II4QIIQQ", data, sh + entsize*i) for i in range(count)]
    dynsym = next(s for s in sections if s[1] == 11)
    return sections[dynsym[6]][4:6]


def branch(source, target):
    return 0x14000000 | (((target-source)//4) & ((1 << 26)-1))


def launch(file, *args):
    return subprocess.run([file, *args], capture_output=True, timeout=5).returncode


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check(editor, tmp, case, expect):
    c = tmp / "client.c"
    is_data = case.startswith("data")
    initial = 42 if case == "data-zero" else 0
    c.write_text(DATA.replace("return *", f"return {initial} + *") if is_data else PROGRAM)
    exe = tmp / "linked"
    layout = "separate-code" if is_data else "noseparate-code"
    subprocess.run([os.environ.get("CC", "cc"), "-no-pie", f"-Wl,-z,{layout},-z,max-page-size=4096,-z,common-page-size=4096", c, "-o", exe], check=True)
    data = prepare(exe)
    ph, = unpack("Q", data, 32)
    phent, count = unpack("HH", data, 54)
    owners = [unpack("II6Q", data, ph + phent*i) for i in range(count)]
    assert [r[1] for r in owners if r[0] == 1 and r[2] <= 65 < r[2]+r[5]] == [4 if is_data else 5]
    entry, = unpack("Q", data, 24)
    if is_data:
        if case == "data-zero":
            data[64:320] = bytes(256)
        else:
            data[65] = 42
    else:
        start = entry - 0x400000
        assert unpack("I", data, start) == (0xd503201f,)  # GNU crt1.o starts with NOP.
        data[64:68] = data[start:start+4]
        put("I", data, 68, branch(68, start+4))
        if case == "branch":
            put("I", data, start, branch(start, 64))
    original, output = tmp / case, tmp / (case + "-edited")
    original.write_bytes(data)
    original.chmod(0o755)
    assert launch(original) == 42
    p = subprocess.run([editor, "--set-rpath", PATHNAME, "--output", output, original], capture_output=True)
    if p.returncode:
        print(case, "refused", digest(data), p.stderr.decode().strip())
        assert expect != "changed"
        return
    output.chmod(0o755)
    shown = subprocess.check_output([editor, "--print-rpath", "--print-needed", output], text=True).splitlines()
    assert shown == [PATHNAME, "libc.so.6"]
    actual = launch(output)
    out = output.read_bytes()
    pos, size = pool_bounds(out)
    print(case, "exit", actual, "pool", (pos, size), "file[65]", data[65], out[65], "sha256", digest(data), digest(out))
    if is_data:
        assert launch(output, "ignore") == 42
    if expect == "changed":
        assert pos == 64
        if case == "data-zero":
            assert all(b == 0 for b in data[pos:pos+size])
        expected = {"control": 42, "branch": -signal.SIGILL, "data": out[65], "data-zero": 42+out[65]}
        assert actual == expected[case]
        assert not is_data or out[65] != data[65]
    elif expect == "preserved":
        assert actual == 42


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor", type=Path)
    parser.add_argument("--expect", choices=["changed", "preserved", "report"], default="report")
    args = parser.parse_args()
    assert platform.machine() == "aarch64"
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory(prefix="patchelf-unsectioned-") as tmp:
        for case in ["control", "branch", "data", "data-zero"]:
            check(args.editor.resolve(), Path(tmp), case, args.expect)
