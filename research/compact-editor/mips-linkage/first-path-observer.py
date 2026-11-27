"""Exercise a running GOT subscriber on each endian of upstream's linked O32 executable."""
import argparse
from pathlib import Path
import struct
from tempfile import TemporaryDirectory

from replay import run


def check(tool, qemu_dir, sysroot, fixtures, work, arch, order):
    program = fixtures / ("no-rpath-" + arch)
    got = run("readelf", "-WA", program)[0]
    assert b"0041084c -32724(gp) 00000000" in got.split(b"Local entries:")[1].split(b"Global entries:")[0]
    data = bytearray(program.read_bytes())
    word = struct.Struct(order + "I")
    assert word.unpack_from(data, 0x1f0) == (10,) and word.unpack_from(data, 0x1f4) == (133,)
    # Replace main's body with a read of the word pointed to by the local GOT slot.
    # lui t0,0x41; lw t1,0x84c(t0); nop; lw v0,0(t1); nop; jr ra; andi v0,v0,255
    for i, op in enumerate([0x3c080041, 0x8d09084c, 0, 0x8d220000, 0, 0x03e00008, 0x304200ff]):
        word.pack_into(data, 0x510 + 4*i, op)
    word.pack_into(data, 0x7ec, 133)  # First word of the redundant greeting in .rodata.
    qemu = [qemu_dir/("qemu-" + arch), "-L", sysroot]

    def observe(file, expected):
        for bind in [[], ["-E", "LD_BIND_NOW=1"]]:
            run(*qemu, *bind, file, rc=expected)

    for label, address, initial in [("constant", 0x4007ec, 133), ("size", 0x4001f4, 133), ("tag", 0x4001f0, 10)]:
        src = work / (arch + "-" + label)
        word.pack_into(data, 0x84c, address)
        src.write_bytes(data)
        src.chmod(0o755)
        observe(src, initial)
        out = src.with_suffix(".out")
        if label == "constant":
            run(tool, "--set-rpath", "$ORIGIN/z", "--output", out, src)
            assert run(tool, "--print-rpath", out)[0] == b"$ORIGIN/z\n"
            observe(out, 133)
            # Apply precisely the same layout to the other source, preserving its original GOT pointer.
            edited = bytearray(out.read_bytes())
            assert word.unpack_from(edited, 0x84c) == (address,)
            for pointer, observed in [(0x4001f4, 143), (0x4001f0, 10)]:
                word.pack_into(edited, 0x84c, pointer)
                diagnostic = src.with_suffix(".unchecked")
                diagnostic.write_bytes(edited)
                diagnostic.chmod(0o755)
                observe(diagnostic, observed)
        else:
            out.write_bytes(b"previous publication")
            run(tool, "--set-rpath", "$ORIGIN/z", "--output", out, src, rc=1)
            assert out.read_bytes() == b"previous publication"
    print(arch, "constant 133 -> 133; size 133 -> 143 if unchecked; adjacent tag 10 -> 10 if unchecked")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ["editor", "qemu-dir", "mips-root", "mipsel-root"]:
        p.add_argument("--" + arg, type=Path, required=True)
    args = p.parse_args()
    fixtures = Path(__file__).resolve().parents[3] / "tests/no-rpath-prebuild"
    with TemporaryDirectory(prefix="patchelf-o32-observer-") as tmp:
        for arch, order in [("mips", ">"), ("mipsel", "<")]:
            check(args.editor, args.qemu_dir, getattr(args, arch + "_root"), fixtures, Path(tmp), arch, order)
