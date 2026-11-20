"""Build the distinct debug companion and loadable named-NOBITS controls."""
import argparse
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work", type=Path)
work = parser.parse_args().work.resolve()
work.mkdir()
(work / "answer.c").write_text("int answer(void) { return 42; }\n")
subprocess.run(["cc", "-g", "-fPIC", "-shared", "-Wl,-rpath,/original/lib",
                "answer.c", "-o", "libanswer.so"], cwd=work, check=True)
subprocess.run(["objcopy", "--only-keep-debug", "libanswer.so", "answer.debug"],
               cwd=work, check=True)
source = (work / "libanswer.so").read_bytes()
if source[:6] != b'\x7fELF\x02\x01':
    raise ValueError("these controls require ELF64 little endian")
base, = struct.unpack_from("<Q", source, 40)
stride, count, names = struct.unpack_from("<3H", source, 58)
table, = struct.unpack_from("<Q", source, base + names * stride + 24)
sections = {}
for row in range(base, base + count * stride, stride):
    index, = struct.unpack_from("<I", source, row)
    start = table + index
    sections[source[start:source.index(0, start)]] = row
for shape, chosen in [("dynamic", [b".dynamic"]), ("both", [b".dynamic", b".dynstr"])]:
    output = bytearray(source)
    for name in chosen:
        struct.pack_into("<I", output, sections[name] + 4, 8)
    (work / (shape + "-named.so")).write_bytes(output)
