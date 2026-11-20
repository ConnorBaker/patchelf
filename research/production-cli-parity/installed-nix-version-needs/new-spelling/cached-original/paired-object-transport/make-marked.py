"""Mark the first mapped zero outside the header, tables, sections and other program payloads."""
from pathlib import Path
import struct
import sys

source, dest, offset = map(Path, sys.argv[1:])
blob = bytearray(source.read_bytes())
ph, sh = struct.unpack_from("<QQ", blob, 32)
stride, count, shstride, shcount = struct.unpack_from("<HHHH", blob, 54)
sections = [struct.unpack_from("<IIQQQQIIQQ", blob, sh + shstride*i) for i in range(shcount)]
segments = [struct.unpack_from("<II6Q", blob, ph + stride*i) for i in range(count)]
covered = [(0,64),(ph,count*stride),(sh,shcount*shstride)]
covered += [(s[4],s[5]) for s in sections if s[1] != 8]
covered += [(s[2],s[5]) for s in segments if s[0] != 1]
end = 0
for start, size in sorted(covered):
    if end < start:
        at = next((i for i in range(end,start) if blob[i] == 0 and
                   any(s[0] == 1 and s[2] <= i < s[2]+s[5] for s in segments)), None)
        if at is not None:
            blob[at] = 0xa5
            dest.write_bytes(blob)
            offset.write_text(str(at))
            break
    end = max(end, start+size)
else:
    raise ValueError("no uncovered mapped zero in these ELF64 inputs")
