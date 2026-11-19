#!/bin/sh -eu
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
from pathlib import Path
import os
import struct
import subprocess
import tempfile

root = Path("../..").resolve()
tool = os.environ["PATCHELF_BIN"]
oracle = os.environ.get("PATCHELF_C_BIN")
if not oracle or not Path(oracle).is_file():
    oracle = None

def output(args):
    return subprocess.check_output([str(a) for a in args])

def program_view(data):
    wide, big = data[4] == 2, data[5] == 2
    order = ">" if big else "<"
    fmt = "HHIQQQIHHHHHH" if wide else "HHIIIIIHHHHHH"
    h = struct.unpack_from(order+fmt, data, 16)
    segments = []
    for i in range(h[9]):
        at = h[4] + i*h[8]
        fields = struct.unpack_from(order+("IIQQQQQQ" if wide else "IIIIIIII"), data, at)
        if wide: kind, flags, off, _, _, size, _, _ = fields
        else: kind, off, _, _, size, _, flags, _ = fields
        segments.append((kind, flags, off, size, at+(4 if wide else 24)+(3 if big else 0)))
    return segments

sources = sorted((root/"tests/no-rpath-prebuild").glob("no-rpath-*"))
sources.extend(sorted((root/"tests/endianness").rglob("main")))
assert len(sources) == 18
classes = set()
with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    for n, source in enumerate(sources):
        data = source.read_bytes()
        classes.add(tuple(data[4:6]))
        before = program_view(data)
        it, = [s for s in before if s[0] == 3]
        old = data[it[2]:it[2]+it[3]].split(b"\0")[0]
        stack = next((s for s in before if s[0] == 0x6474e551), None)
        reads = ["--print-interpreter", "--print-os-abi", "--print-rpath",
                 "--print-execstack", "--print-needed", source]
        got = output([tool, *reads])
        assert got.splitlines()[0] == old
        if oracle: assert got == output([oracle, *reads]), source

        out = work/f"{n}.abi"
        output([tool, "--set-os-abi", "Linux", "--output", out, source])
        expected = bytearray(data)
        expected[7] = 3
        assert out.read_bytes() == expected

        if stack:
            out = work/f"{n}.stack"
            op = "--clear-execstack" if stack[1] & 1 else "--set-execstack"
            output([tool, op, "--output", out, source])
            expected = bytearray(data)
            expected[stack[4]] ^= 1
            assert out.read_bytes() == expected, source
            if oracle:
                co = work/f"{n}.oracle"
                output([oracle, op, "--output", co, source])
                assert co.read_bytes() == expected, source

        # Distinct implementations need agree on the HT and section readers;
        # the shorter interpreter may use the original extent or another extent.
        if data[4:6] != b"\2\1":
            out = work/f"{n}.interp"
            output([tool, "--set-interpreter", "/x", "--output", out, source])
            after = out.read_bytes()
            ip, = [s for s in program_view(after) if s[0] == 3]
            assert after[ip[2]:ip[2]+ip[3]].split(b"\0")[0] == b"/x"
            assert output([tool, "--print-interpreter", out]) == b"/x\n"
            if oracle: assert output([oracle, "--print-interpreter", out]) == b"/x\n"

        assert source.read_bytes() == data
    assert classes == {(1,1), (1,2), (2,1), (2,2)}

    # Native process execution after a class-independent header edit.
    native, edited = work/"native", work/"edited"
    subprocess.run([os.environ.get("CC","cc"), "-x","c","-","-o",native],
                   input=b'#include <stdio.h>\nint main(void){puts("ok");}\n',check=True)
    output([tool, "--set-os-abi", "Linux", "--output", edited, native])
    assert output([edited]) == output([native]) == b"ok\n"
PY
