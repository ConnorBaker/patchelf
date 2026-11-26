"""Two alignment choices consume the same complete stream and elect different records."""
import struct
import subprocess
from pathlib import Path


def exercise(out, rows, cache_shdr, packet, provider, env):
    src = out.read_bytes()
    assert len(packet) == 104
    def words(*values):
        return struct.pack("<" + "I"*len(values), *values)
    front = words(4,4,1) + b"Fst\0" + bytes(4) + words(0,4,120) + b"Four" + words(4,4,3) + b"GNU\0" + bytes(4)
    stream, rest = front + packet, front
    assert (len(front),len(stream)) == (56,160)
    ph = rows(src)
    at, load = max((x for x in ph if x[1][0] == 1), key=lambda x: x[1][3])
    notes = [k for k,p in ph if p[0] == 4]
    spares = [k for k,p in ph if p[0] in (0x6474e550,0x6474e551)]
    slots = sorted(notes + spares[:2-len(notes)])
    assert len(slots) == 2
    base = bytearray(src)
    base.extend(bytes(-len(base)%8))
    start = len(base)
    base.extend(stream + stream + rest)
    struct.pack_into("<QQ", base, at+32, len(base)-load[2], max(load[6],len(base)-load[2]))
    def select(data, slot, pos, n, align):
        va = load[3]+pos-load[2]
        struct.pack_into("<IIQQQQQQ",data,slots[slot],4,4,pos,va,va,n,n,align)

    def live(file, expected):
        result = subprocess.check_output([out.parent/"observe",file]).splitlines()
        assert [bytes.fromhex(row.split()[-1].decode()) for row in result if row.startswith(b"segment 4 ")] == expected
        assert result[-1] == f"package {provider[0]}".encode()

    for chosen, label in enumerate(("front","back")):
        data = base.copy()
        for j in range(2):
            select(data,j,start+j*len(stream),len(stream),4 if j == chosen else 8)
        file = out.parent/(label+".so")
        file.write_bytes(data)
        live(file,[stream,stream])
        # With an SHT, GNU readelf displays only the named notes. Keep the entire PHT unchanged.
        diag = data.copy()
        struct.pack_into("<Q",diag,40,0)
        struct.pack_into("<HH",diag,60,0,0)
        probe = out.parent/"program-notes"
        probe.write_bytes(diag)
        sections = subprocess.check_output(["readelf","-nW",probe]).split(b"Displaying notes found at file offset ")[1:]
        assert [j for j,group in enumerate(sections) if b"\n  NixOS " in group] == [chosen]
        # Retarget just the recognized carrier at the remaining, unchanged foreign bytes.
        struct.pack_into("<II",data,cache_shdr,0,0)
        select(data,chosen,start+2*len(stream),len(rest),4)
        erased = out.parent/(label+"-erased.so")
        erased.write_bytes(data)
        live(erased,[rest,stream] if chosen == 0 else [stream,rest])
    left,right = ((out.parent/(n+".so")).read_bytes() for n in ("front","back"))
    assert [i for i,(a,b) in enumerate(zip(left,right,strict=True)) if a != b] == [p+48 for p in slots]
    subprocess.run(["lean","-DwarningAsError=true",Path(__file__).with_name("CacheOrigin.lean").resolve()],
                   env=env, check=True)
