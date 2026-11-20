#!/bin/sh -eu
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
import os
import platform
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

tool = os.environ["PATCHELF_BIN"]
oracle = os.environ.get("PATCHELF_UPSTREAM_2B4B49D")
tag = 0x6ffffffb
bit = 0x800

def table(data):
    width = 8 if data[4] == 2 else 4
    order = ">" if data[5] == 2 else "<"
    def unpack(fmt, at):
        return struct.unpack_from(order + fmt, data, at)
    hdr = unpack("HHIQQQIHHHHHH" if width == 8 else "HHIIIIIHHHHHH", 16)
    for i in range(hdr[9]):
        ph = hdr[4] + i*hdr[8]
        row = unpack("IIQQQQQQ" if width == 8 else "IIIIIIII", ph)
        if row[0] == 2:
            start, size = (row[2], row[5]) if width == 8 else (row[1], row[4])
            pair = struct.Struct(order + ("QQ" if width == 8 else "II"))
            physical = list(pair.iter_unpack(data[start:start+size]))
            end = next(j for j, (key, _) in enumerate(physical) if key == 0)
            return start, pair, physical, end, hdr
    raise AssertionError("missing PT_DYNAMIC")

def trial(source, dest):
    data = source.read_bytes()
    start, pair, physical, end, _ = table(data)
    indices = [i for i, (key, _) in enumerate(physical[:end]) if key == tag]
    idx = indices[0] if indices else end
    old = physical[idx][1] if idx < end else 0
    want = bytearray(data)
    # The upstream reader selects the first flags value and glibc selects the last.
    for i in {idx, indices[-1] if indices else end}:
        pair.pack_into(want, start+i*pair.size, tag, (physical[i][1] if i < end else 0) | bit)
    subprocess.run([tool, "--output", dest, "--no-default-lib", source], check=True)
    assert dest.read_bytes() == want, source
    subprocess.run([tool, "--no-default-lib", dest], check=True)
    assert dest.read_bytes() == want, source
    if oracle and Path(oracle).is_file():
        ref = dest.with_suffix(".cpp")
        subprocess.run([oracle, "--output", ref, "--no-default-lib", source], check=True)
        _, _, rows, n, _ = table(ref.read_bytes())
        value = next(v for k,v in rows[:n] if k == tag)
        endian = "big" if data[5] == 2 else "little"
        hostbit = int.from_bytes(bit.to_bytes(pair.size//2,sys.byteorder),endian)
        assert value == old | hostbit, (source, old, value)
    return idx, end

root = Path("../..")
with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    for name in ["mips","powerpc","s390"]:
        source = root/"tests/no-rpath-prebuild"/("no-rpath-"+name)
        idx, end = trial(source,work/(name+".elf"))
        assert idx == end
    ppc = root/"tests/endianness/ppc64/main"
    trial(ppc,work/"ppc64.elf")
    duplicate = bytearray(ppc.read_bytes())
    start, pair, physical, end, _ = table(duplicate)
    assert physical[end+1] == (0,0)
    pair.pack_into(duplicate,start+end*pair.size,tag,0x20)
    fixture = work/"duplicate"
    fixture.write_bytes(duplicate)
    trial(fixture,work/"selected-ends")
    assert physical[end+2] == (0,0)
    pair.pack_into(duplicate,start+(end+1)*pair.size,tag,0x10)
    fixture.write_bytes(duplicate)
    trial(fixture,work/"untouched-middle")
    if platform.machine() == "aarch64":
        c = work/"sample.c"
        c.write_text("int answer(void){ return 42; }\n")
        for abi in ["ilp32","lp64"]:
            for flag in ["lazy","now","nodefaultlib"]:
                source = work/(abi+"-"+flag+".so")
                subprocess.run(["gcc","-mbig-endian","-mabi="+abi,"-shared","-nostdlib","-fPIC",c,
                                "-Wl,-z,"+flag+",-soname,libsample.so","-o",source],check=True)
                idx, end = trial(source,work/"out.elf")
                assert (idx == end) == (flag == "lazy")
    # A nonzero spare row and an unrelated declared section covering a changed
    # flag are independent refusal controls. The final byte arrays stay private.
    source = root/"tests/no-rpath-prebuild/no-rpath-powerpc"
    data = source.read_bytes()
    start, pair, physical, end, hdr = table(data)
    for case in ["spare","section","shadow"]:
        bad = bytearray(data)
        if case == "spare":
            pair.pack_into(bad,start+(end+1)*pair.size,1,0)
        elif case == "section":
            # Point a PROGBITS declaration at the proposed new row.
            idx = next(i for i in range(1,hdr[11]) if
                       struct.unpack_from(">I",bad,hdr[5]+i*hdr[10]+4)[0] == 1)
            at = hdr[5]+idx*hdr[10]
            struct.pack_into(">II",bad,at+16,start+end*pair.size,1)
        else:
            # A second LOAD shadows one runtime byte without covering the
            # whole DYNAMIC. A unique full-table owner alone misses this case.
            phs = [hdr[4]+j*hdr[8] for j in range(hdr[9])]
            dynamic = next(o for o in phs if struct.unpack_from(">I",bad,o)[0] == 2)
            address = struct.unpack_from(">I",bad,dynamic+8)[0]
            spare = next(o for o in phs if struct.unpack_from(">I",bad,o)[0] == 0x6474e551)
            struct.pack_into(">IIIIIIII",bad,spare,1,0,address+end*pair.size,0,1,1,4,1)
        path = work/(case+".bad")
        path.write_bytes(bad)
        res = subprocess.run([tool,"--set-os-abi","FreeBSD","--no-default-lib",path],
                             capture_output=True)
        assert res.returncode and path.read_bytes() == bad
        assert {"spare": b"missing spare", "section": b"overlap retained",
                "shadow": b"partial or zero-fill LOAD backing"}[case] in res.stderr, res.stderr
print("PASS class-ordered FLAGS_1 read/write, spare selection, bit preservation and atomic refusal")
PY
