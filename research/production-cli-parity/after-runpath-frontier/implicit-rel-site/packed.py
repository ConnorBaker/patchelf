"""Re-encode the three callback fixtures as ELF32 packed relative relocations."""
from pathlib import Path
import argparse
import hashlib
import json
import struct
import subprocess


def packed(source, bitmap):
    data = bytearray(source.read_bytes())
    def word(position):
        return struct.unpack_from("<I", data, position)[0]
    def put(position, value):
        struct.pack_into("<I", data, position, value)
    assert data[:6] == b"\x7fELF\x01\x01" and word(16) == (3 << 16) + 3
    # These generated sources use identity mapping for the REL table.
    headers = [word(28) + 32*i for i in range(struct.unpack_from("<H", data, 44)[0])]
    dynamic, = [p for p in headers if word(p) == 2]
    rows = {}
    for pos in range(word(dynamic+4), word(dynamic+4)+word(dynamic+16), 8):
        tag = word(pos)
        if tag == 0:
            break
        rows[tag] = pos
    rel = word(rows[17]+4)
    assert word(rows[18]+4) == word(rows[19]+4) == 8 and word(rel+4) == 8
    assert rows[0x6ffffffa] == pos-8 and word(rows[0x6ffffffa]+4) == 1
    for old, new in ((17,36), (18,35), (19,37)):
        put(rows[old], new)
    put(rows[19]+4, 4)
    put(rows[0x6ffffffa], 0)
    put(rows[0x6ffffffa]+4, 0)
    if bitmap:
        # The guest uses a stored displacement to load its callback site.
        # Make that site independent of the first packed address record.
        assert data[0x100c:0x100e] == b"\x8b\x8b" and word(0x100e) == rel
        slot = rows[0x6ffffffa]+4
        put(0x100e, slot)
        put(slot, word(rel))  # Ignored payload of the first DT_NULL.
        put(rel, word(rel)-4)  # The next bitmap selects the live site.
    put(rel+4, 3 if bitmap else 1)
    sections = [word(32) + 40*i for i in range(struct.unpack_from("<H", data, 48)[0])]
    section, = [h for h in sections if word(h+4) == 9 and word(h+16) == rel]
    put(section+4, 19)
    put(section+24, 0)
    put(section+36, 4)
    return data, rel


def check(args):
    args.out.mkdir()
    rows = {}
    for name in ("base-alias", "base-disjoint", "spare-alias"):
        src = args.out / name
        data, rel = packed(args.fixtures / name, args.bitmap)
        src.write_bytes(data)
        src.chmod(0o755)
        out = args.out / (name+".set")
        subprocess.run([args.cli, "--set-rpath", "xx/bbb", "--output", out, src], check=True)
        out.chmod(0o755)
        results = []
        for f in (src, out):
            binary = f.read_bytes()
            guest = subprocess.run([args.qemu, "-L", args.sysroot, f], capture_output=True)
            query = subprocess.check_output([args.cli, "--print-rpath", f]).strip()
            results.append(dict(sha256=hashlib.sha256(binary).hexdigest(), exit=guest.returncode,
                                packed=binary[rel:rel+8].hex(), path=query.decode("ascii")))
        assert results[0]["packed"] == results[1]["packed"]
        assert [r["path"] for r in results] == ["xx/aaa", "xx/bbb"]
        assert results[0]["exit"] == 35
        rows[name] = results
    print(json.dumps(dict(cli=hashlib.sha256(args.cli.read_bytes()).hexdigest(), cases=rows), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bitmap", action="store_true")
    for field in ("fixtures", "out", "cli", "qemu", "sysroot"):
        parser.add_argument(field, type=Path)
    check(parser.parse_args())
