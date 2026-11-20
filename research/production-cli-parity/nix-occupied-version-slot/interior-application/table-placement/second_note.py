"""Give the second actual NOTE record a second program owner in an ELF64 little-endian control."""
import argparse
import struct
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("original", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
data = bytearray(args.original.read_bytes())
assert data[:6] == b"\x7fELF\x02\x01"
pht = struct.unpack_from("<Q", data, 32)[0]
width, count = struct.unpack_from("<HH", data, 54)
entries = [pht+i*width for i in range(count)]
[note] = [i for i in entries if struct.unpack_from("<I", data,i)[0]==4]
[extra] = [i for i in entries if struct.unpack_from("<I", data,i)[0]==0x6474e551]
kind, flags, offset, va, pa, file_size, mem_size, align = struct.unpack_from("<II6Q",data,note)
assert file_size == mem_size and align == 4
name, desc, _ = struct.unpack_from("<3I",data,offset)
skip = 12+((name+3)//4)*4+((desc+3)//4)*4
assert 0 < skip < file_size
struct.pack_into("<II6Q",data,extra,kind,flags,offset+skip,va+skip,pa+skip,
                 file_size-skip,mem_size-skip,align)
with args.output.open("xb") as stream:
    stream.write(data)
args.output.chmod(0o755)
