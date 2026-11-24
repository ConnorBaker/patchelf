"""Generate GNU originals for FlagQualify.lean in a new directory."""
from pathlib import Path
import struct
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "editor/tests"))
from nodeflib_formats import FLAGS1, words


def make_sources(out):
    out.mkdir()
    (out / "app.s").write_text('.section .interp,"a"\n.asciz "/fixture/ld.so"\n.text\n.global _start\n_start: ret\n')
    for abi in ("ilp32", "lp64"):
        for order in ("EL", "EB"):
            emulation = "aarch64linux" + ("32" if abi == "ilp32" else "") + ("b" if order == "EB" else "")
            name = abi + order
            subprocess.run(["as", "-mabi=" + abi, "-" + order, "-o", "app.o", "app.s"], cwd=out, check=True)
            subprocess.run(["ld", "-m", emulation, "-shared", "-soname", "libtarget.so", "-o", name, "app.o"], cwd=out, check=True)
            raw = bytearray((out / name).read_bytes())
            rows, width, endian = words(raw)
            position = next(pos for tag, _, pos in rows if tag == 14)
            def store(pos, value):
                raw[pos:pos+2*width] = FLAGS1.to_bytes(width, endian) + value.to_bytes(width, endian)
            store(position, 33)
            (out / name).write_bytes(raw)
            store(rows[-1][2], 0)
            (out / (name + "-dup")).write_bytes(raw)

    raw = (out / "lp64EL").read_bytes()
    shoff, = struct.unpack_from("<Q", raw, 40)
    stride, count = struct.unpack_from("<HH", raw, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", raw, shoff+i*stride) for i in range(count)]
    symbols = next(row for row in sections if row[1] == 11)
    dyn = next(row for row in sections if row[1] == 6)
    strings = sections[symbols[6]]
    for pos in range(symbols[4], symbols[4]+symbols[5], symbols[9]):
        name, _, other, _, _, _ = struct.unpack_from("<IBBHQQ", raw, pos)
        if raw.startswith(b"_start\0", strings[4]+name):
            for delta in range(3):
                changed = bytearray(raw)
                struct.pack_into("<BBHQQ", changed, pos+4, 17, other, sections.index(dyn), dyn[3]+8+delta, 1)
                (out / f"watch{delta}").write_bytes(changed)
            return
    raise ValueError("missing GNU _start symbol")


if __name__ == "__main__":
    make_sources(Path(sys.argv[1]))
