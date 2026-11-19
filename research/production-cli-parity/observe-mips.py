"""Observe RLD_MAP_REL via PT_DYNAMIC on the valid MIPS32LE fixtures."""
import json
from pathlib import Path
import struct
import sys


def mapping(path):
    data = path.read_bytes()
    if data[:6] != b'\x7fELF\x01\x01' or struct.unpack_from('<H', data, 18)[0] != 8:
        raise ValueError('expected an ELF32 little-endian MIPS input')
    phoff, shoff = struct.unpack_from('<II', data, 28)
    ps, pn, ss, sn, ni = struct.unpack_from('<HHHHH', data, 42)
    program = [struct.unpack_from('<8I', data, phoff+i*ps) for i in range(pn)]
    section = [struct.unpack_from('<10I', data, shoff+i*ss) for i in range(sn)]
    stringbase = section[ni][4]
    region, = [s for s in section if data[stringbase+s[0]:].split(b'\0', 1)[0] == b'.rld_map']
    dynamic, = [p for p in program if p[0] == 2]
    rows = list(struct.iter_unpack('<II', data[dynamic[1]:dynamic[1]+dynamic[4]]))
    i, rel = next((i,v) for i,(t,v) in enumerate(rows) if t == 0x70000035)
    address = dynamic[2] + i*8
    dest = (address + rel) % 2**32
    return dict(slot_index=i, slot_address=address, relative=rel, target=dest, named_section=region[3], match=dest==region[3])


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        print(json.dumps({"file": filename, **mapping(Path(filename))}))
