"""Generate and run the frozen ARMhf and s390x SONAME allocation controls."""
import argparse
import hashlib
import json
import struct
import subprocess
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def edit(source, offset, data):
    return source[:offset] + data + source[offset + len(data):]


def variants(arch, original):
    yield arch + "-ordinary", "accept", original
    if arch == "arm":
        fmt, flags, note = "<", 108, 276
    else:
        fmt, flags, note = ">", 68, 456
    assert struct.unpack_from(fmt + "I", original, flags) == (5,)
    yield arch + "-rw", "refuse", edit(original, flags, struct.pack(fmt + "I", 7))
    assert struct.unpack_from(fmt + "III", original, note) == (4, 20, 3)
    for label, disposition, kind in [("cache", "refuse", 0x63a86cb6), ("adjacent", "accept", 0x63a86cb7)]:
        payload = struct.pack(fmt + "III", 6, 16, kind) + b"NixOS\0\0\0" + bytes(16)
        yield arch + "-" + label, disposition, edit(original, note, payload)


def shifted_rel(original):
    def u32(pos):
        return struct.unpack_from("<I", original, pos)[0]
    count = struct.unpack_from("<H", original, 44)[0]
    base = u32(28)
    ph, = (p for p in range(base, base + 32*count, 32) if u32(p) == 2)
    start, address = u32(ph+4), u32(ph+8)
    row, = (r for r in range(start, start+u32(ph+16), 8) if u32(r) == 17)
    for label, disposition, delta in [("clear", "accept", 104), ("overlap", "refuse", 0)]:
        yield label, disposition, edit(original, row+4, struct.pack("<I", address+delta))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ["editor", "arm", "s390x", "out"]:
        ap.add_argument("--" + name, type=Path, required=True)
    a = ap.parse_args()
    a.out.mkdir(parents=True)
    root = a.out.resolve()
    expected = json.loads(Path(__file__).with_name("expected.json").read_text())
    arm = a.arm.read_bytes()
    records = []
    lines = []
    text = "libz-0123456789abcdef.so.1"
    for name, disposition, content in [*variants("arm", arm), *variants("s390x", a.s390x.read_bytes()), *shifted_rel(arm)]:
        src, dst = root / (name + ".so"), root / (name + " output.so")
        src.write_bytes(content)
        dst.write_bytes(b"UNCHANGED")
        p = subprocess.run([a.editor.resolve(), "--set-soname", text, "--output", dst, src], capture_output=True)
        assert src.read_bytes() == content
        if disposition == "refuse":
            assert dst.read_bytes() == b"UNCHANGED"
        records.append(dict(case=name, result=p.returncode, source=digest(content), output=digest(dst.read_bytes()),
                            diagnostic=p.stderr.decode().strip()))
        lines.append("\t".join(map(str, (name, disposition, src, text, dst))))
    assert records == expected, "source, output or normal command outcome differs"
    (root / "cases.tsv").write_text("\n".join(lines) + "\n")
    (root / "results.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    main()
