"""A one-byte exported object reads the elected program header through its original VA."""
import struct
import subprocess
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
p = runpy.run_path(str(HERE/"package-observation.py"))


def move_object(src, value, declared=True):
    """Point the exported symbol and its allocated section at an original VA."""
    sh, stride, all_rows = p["sections"](src)
    marked = bytearray(src)
    table, = [s for s in all_rows if s[1] == 11]
    names = all_rows[table[6]]
    pool = src[names[4]:names[4]+names[5]]
    sym, = [at for at in range(table[4],table[4]+table[5],table[9]) if
            pool[struct.unpack_from("<I",src,at)[0]:].split(b"\0",1)[0] == b"declared_byte"]
    owner, = struct.unpack_from("<H",src,sym+6)
    assert src[sym+4]&15 == 1 and struct.unpack_from("<Q",src,sym+16)[0] == 1
    # The allocated section covers the object's VA. Its nominal file bytes
    # stay disjoint from the program directory read through that VA.
    struct.pack_into("<Q",marked,sh+owner*stride+16,value)
    struct.pack_into("<Q",marked,sym+8,value)
    if not declared:
        marked[sym+4] &= 0xf0
    return marked


def exercise(stock, env):
    src = stock.read_bytes()
    sections = dict(p["fixture"]["sections"](src))
    note = sections[p["CACHE"].encode()]
    ph, = [at for at,row in p["rows"](src) if row[0] == 4 and row[3] == note[3]]
    load, = [row for _,row in p["rows"](src) if row[0] == 1 and row[2] <= ph and ph+1 < row[2]+row[5]]
    for delta,label in [(0,"subscriber"),(1,"dedicated")]:
        value = ph - load[2] + load[3] + delta
        marked = move_object(src,value)
        target = stock.parent/f"subscriber-{delta}.so"
        target.write_bytes(marked)
        out = target.with_suffix(".out")
        expected = str(src[ph+delta]).encode()
        assert p["run"](stock.parent/"call",target,"declared").strip() == expected
        subprocess.run(["lean","--run",HERE/"DedicatedRealizationCheck.lean",target,out,label],env=env,check=True)
        if delta:
            assert p["run"](stock.parent/"call",out,"declared").strip() == expected
        else:
            assert not out.exists()
            # Remove only the OBJECT declaration. dlsym still reaches the
            # same address and witnesses the changed byte on the admitted edit.
            marked = move_object(src,value,declared=False)
            control = stock.parent/"undeclared.so"
            control.write_bytes(marked)
            out = control.with_suffix(".out")
            assert p["run"](stock.parent/"call",control,"declared").strip() == expected
            subprocess.run(["lean","--run",HERE/"DedicatedRealizationCheck.lean",control,out,"dedicated"],env=env,check=True)
            assert p["run"](stock.parent/"call",out,"declared").strip() == b"0"
