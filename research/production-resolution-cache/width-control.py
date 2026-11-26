"""Give the declared PT_NOTE and its mapped cache different source bytes."""
from pathlib import Path
import struct
import subprocess


def exercise(out, rows, cache_va, packet, env):
    data = out.read_bytes()
    slot, ph = next((slot, p) for slot, p in rows(data)
                    if p[0] == 4 and p[3] <= cache_va < p[3]+p[5])
    mapped = data[ph[2]:ph[2]+ph[5]]
    where = cache_va-ph[3]
    assert mapped[where:where+len(packet)] == packet
    foreign = bytearray(mapped)
    struct.pack_into("<I", foreign, where+8, 3)
    split = bytearray(data)
    split.extend(bytes(-len(split) % max(4, ph[7])))
    nominal_offset = len(split)
    split.extend(foreign)
    struct.pack_into("<Q", split, slot+8, nominal_offset)
    src = out.parent/"different-nominal.so"
    src.write_bytes(split)
    runtime = subprocess.check_output([out.parent/"observe", src]).splitlines()
    assert b"package 49" == runtime[-1]  # The first byte of zlibVersion().
    selected = [line.split()[-1] for line in runtime
                if line.startswith(b"segment 4 ") and int(line.split()[2], 16) == ph[3]]
    assert [bytes.fromhex(x.decode()) for x in selected] == [mapped]
    assert bytes(foreign) != mapped and split[nominal_offset:nominal_offset+ph[5]] == foreign
    subprocess.run(["lean", "--run", Path(__file__).with_name("WidthCase.lean").resolve(),
                    src, out, str(len(foreign)), str(len(mapped)-len(packet))], env=env, check=True)
