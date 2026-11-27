"""Test the independently elected object readings promised by TableReplacement.edit_realizes.

Run with the selected theory built and its Lake SDK on PATH:
  python3 -B research/compact-editor/strict-shorter/program-extent/operand-origins.py
See theory/ElfTheory/TableReplacement.lean (readings, observe, edit_realizes) and
the target election in theory/ElfTheory/PoolUses.lean (objectAt, reading).
"""
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[3] / "theory"
sys.path.insert(0, str(THEORY / "tests"))
from soname import COMMAND, READERS, run, sections


def fixture(root):
    first = root / "source.so"
    run("cc", "-nostdlib", "-shared", "-fPIC", "-Wl,--hash-style=sysv,-soname,/same,-rpath,/same",
        "-x", "c", "-", "-o", first, input=b"char observed[1]={0x2a};")
    data = bytearray(first.read_bytes())
    assert data[4:6] == bytes((2, 1))
    ps, ss = READERS["rows"](data)
    fields, *_, pool = READERS["roots"](data, ps, ss)
    operands = {tag: (value, pos) for tag, value, pos in fields if tag in (14, 29)}
    index, word = operands[29]
    assert operands[14][0] == index and READERS["spelling"](pool, index) == b"/same"
    dynamic_index, _, dynamic = sections(data, ss)[b".dynamic"]
    count = 0
    for _, table in ss:
        if table[1] in (2, 11):
            names = ss[table[6]][1][4]
            for at in range(table[4], table[4] + table[5], table[9]):
                name, = struct.unpack_from("<I", data, at)
                if READERS["spelling"](data, names + name) == b"observed":
                    assert data[at + 4] & 15 == 1 and struct.unpack_from("<Q", data, at + 16) == (1,)
                    struct.pack_into("<HQ", data, at + 6, dynamic_index, dynamic[3] + word - dynamic[4])
                    count += 1
    assert count == 2
    first.write_bytes(data)
    for tag, (_, pos) in operands.items():
        struct.pack_into("<Q", data, pos - 8, 14 if tag == 29 else 29)
    second = root / "swapped.so"
    second.write_bytes(data)
    return first, second, word


with TemporaryDirectory(prefix="elf-operand-origins-") as directory:
    old, swapped, pos = fixture(Path(directory))
    for file in old, swapped:
        assert run(COMMAND, "--print-soname", "--print-rpath", file).stdout == b"/same\n/same\n"
        child = "import ctypes as c,sys; print(c.c_ubyte.in_dll(c.CDLL(sys.argv[1]),'observed').value)"
        assert int(run(sys.executable, "-c", child, file).stdout) == old.read_bytes()[pos]
    subprocess.run(["lake", "env", "lean", "--run", HERE / "OperandOrigins.lean", old, swapped, str(pos)],
                   cwd=THEORY, check=True)
