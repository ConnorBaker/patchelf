"""Split one Vernaux across two LOADs, using the address-width fixture's AArch64 DSOs."""
import argparse
import hashlib
from itertools import product
import json
from pathlib import Path
import struct
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("base", type=Path, help="output directory from ../address-width/replay.py")
parser.add_argument("editor", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
base = args.base.resolve()
out = args.output.resolve()
out.mkdir(exist_ok=False)
for mode, value in (("old", 35), ("new", 88)):
    dest = out / mode
    dest.mkdir()
    subprocess.run(["cc", "-fuse-ld=bfd", "-fPIC", "-shared", "-nostdlib", "-x", "c", "-",
                    "-Wl,-soname,libhiapi.so", f"-Wl,--version-script,{base / 'api.map'}",
                    "-o", dest / "libhiapi.so"], input=f"int api(void) {{ return {value}; }}",
                   text=True, check=True)
initial = (base / "ver-60000.so").read_bytes()
ordinary = (base / "consumer.so").read_bytes()
pht, sht = struct.unpack_from("<QQ", initial, 32)
pw, pn, sw, sn, names = struct.unpack_from("<5H", initial, 54)
programs = [pht + i * pw for i in range(pn)]
sections = [sht + i * sw for i in range(sn)]
names_pos, = struct.unpack_from("<Q", initial, sections[names] + 24)
by_name = {initial[names_pos + struct.unpack_from("<I", initial, s)[0]:].split(b"\0", 1)[0]: s for s in sections}
header, = [p for p in programs if struct.unpack_from("<Q", initial, p + 16)[0] == 0x60000]
spare, = [p for p in programs if struct.unpack_from("<I", initial, p)[0] == 0x6474e550]
pos, = struct.unpack_from("<Q", initial, header + 8)
aux = initial[pos + 16:pos + 32]
assert len(aux) == 16 and pos == 0x20000
def call(file):
    code = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())"
    result = subprocess.run([sys.executable, "-c", code, file], capture_output=True)
    return [result.returncode, result.stdout.decode().strip(), result.stderr.decode().strip()]
rows = []
pairs = []
for addr, before, gap in product((0x60000, 0x100000000), (4, 8, 12), (0, 65536)):
    b = bytearray((base / f"ver-{addr:x}.so").read_bytes())
    boundary = pos + 65536
    tail = boundary + gap
    b.extend(bytes(tail + 16 - len(b)))
    struct.pack_into("<QQ", b, header + 32, 65536, 65536)
    struct.pack_into("<II6Q", b, spare, 1, 4, tail, addr + 65536, addr + 65536, 16, 16, 65536)
    struct.pack_into("<I", b, pos + 8, 65536 - before)
    b[boundary - before:boundary] = aux[:before]
    b[tail:tail + 16 - before] = aux[before:]
    # Keep the independent SHT version requirement at its original location.
    ver = by_name[b".gnu.version_r"]
    b[ver + 16:ver + 40] = ordinary[ver + 16:ver + 40]
    struct.pack_into("<QQQ", b, by_name[b".eh_frame_hdr"] + 16, addr, pos, 65536)
    struct.pack_into("<QQ", b, by_name[b".comment"] + 24, tail, 16)
    src = out / f"addr-{addr:x}-cut-{before}-gap-{gap}.so"
    dst = out / f"target-{src.name}"
    src.write_bytes(b)
    result = subprocess.run([args.editor, "--set-rpath", "$ORIGIN/new", "--output", dst, src], capture_output=True)
    row = dict(addr=hex(addr), cut=before, gap=gap, source=call(src), rc=result.returncode, error=result.stderr.decode(),
               source_sha256=hashlib.sha256(b).hexdigest())
    if result.returncode == 0:
        row.update(target=call(dst), printed=subprocess.check_output([args.editor, "--print-rpath", dst], text=True).strip(),
                   target_sha256=hashlib.sha256(dst.read_bytes()).hexdigest())
    rows.append(row)
    pairs.append("\t".join((src.stem, str(src), str(dst))))
(out / "pairs.tsv").write_text("\n".join(pairs) + "\n")
print(json.dumps(rows, indent=2))
