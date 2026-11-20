"""Replay the opaque/NOTE alias experiment with frozen AArch64 input and editors."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import struct
import subprocess

PH = struct.Struct("<II6Q")
SH = struct.Struct("<II4QII2Q")
OPAQUE = 0x600000FB
SOURCE = "0741fb7c6bc851ae4557728930c36ff7ebd15aabd42332fbffd5241baf9fb45b"
EDITOR = "4ff4f6deb95deffe99dd5e3d5cd4e8833e4d472cf24da41bcea1e091230b199c"
UPSTREAM = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
REQUEST = "/lib/" + "z" * 200


def digest(data):
    return hashlib.sha256(data).hexdigest()


def table(data, programs):
    pos = 32 if programs else 40
    offset = struct.unpack_from("<Q", data, pos)[0]
    size, count = struct.unpack_from("<HH", data, 54 if programs else 58)
    layout = PH if programs else SH
    assert size == layout.size
    return [(p, layout.unpack_from(data, p)) for p in range(offset, offset + count * size, size)]


def sole(rows):
    value, = rows
    return value


def save(path, raw):
    path.write_bytes(raw)
    path.chmod(0o755)
    return path


def views(raw):
    return [(row, raw[row[2]:row[2]+row[5]]) for _, row in table(raw, True)
            if row[0] in (4, OPAQUE)]


def observe(path, source):
    raw = path.read_bytes()
    original = views(source)
    current = views(raw)
    guest = subprocess.run([path, "3612", "application-owned-bytes-read-by-the-running-ELF"],
                           capture_output=True)
    programs = []
    for kind in (4, OPAQUE):
        before = [(r, v) for r, v in original if r[0] == kind]
        after = [(r, v) for r, v in current if r[0] == kind]
        programs.append({"type": hex(kind),
            "offset_address_size_flags": [[r[2], r[3], r[5], r[1]] for r, _ in after],
            "complete_payload_equal": b"".join(v for _, v in after) == b"".join(v for _, v in before),
            "source_headers_equal": [r for r, _ in after] == [r for r, _ in before]})
    return {"sha256": digest(raw), "guest": guest.returncode, "programs": programs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["source", "editor", "upstream", "strip", "work"]:
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    args.work.mkdir(exist_ok=False)
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    src = args.source.read_bytes()
    assert digest(src) == SOURCE
    assert digest(args.editor.read_bytes()) == EDITOR and digest(args.upstream.read_bytes()) == UPSTREAM

    def edited(editor, original, name):
        out = args.work / name
        subprocess.run([editor, "--set-rpath", REQUEST, "--output", out, original], check=True)
        out.chmod(0o755)
        return out

    orig = save(args.work / "original", src)
    cases = {"source": orig, "public": edited(args.editor, orig, "public"),
             "upstream": edited(args.upstream, orig, "upstream")}
    old_slot, old = sole((p, r) for p, r in table(src, True) if r[0] == OPAQUE)
    begin, size = old[2], old[5]
    known = bytearray(src)
    struct.pack_into("<I", known, old_slot, 4)
    base = edited(args.editor, save(args.work / "two-notes", known), "placed").read_bytes()
    slot, subgroup = sole((p, r) for p, r in table(base, True) if r[0] == 4 and r[5] == size)
    assert subgroup[2] != begin and base[subgroup[2]:subgroup[2]+size] == src[begin:begin+size]
    assert base[begin:begin+size] == bytes(size)
    for name in ["retarget", "empty", "fixed", "rebind", "additional"]:
        raw = bytearray(base)
        if name == "retarget":
            struct.pack_into("<I", raw, slot, OPAQUE)
        else:
            PH.pack_into(raw, slot, *old)
            if name != "empty":
                raw[begin:begin+size] = src[begin:begin+size]
        if name == "rebind":
            section, _ = sole((p, r) for p, r in table(raw, False) if r[1] == 7 and r[4] == subgroup[2])
            struct.pack_into("<QQ", raw, section + 16, old[3], begin)
        if name == "additional":
            sections = table(raw, False)
            assert sections[-1][0] + SH.size == len(raw)
            raw.extend(SH.pack(0, 1, 2, old[3], begin, size, 0, 0, old[7], 0))
            struct.pack_into("<H", raw, 60, len(sections) + 1)
        cases[name] = save(args.work / name, raw)

    expected = {"source": (0,3,1,1,1,1), "public": (0,-11,1,1,1,1),
                "upstream": (0,3,1,0,1,0), "retarget": (0,3,1,1,1,1),
                "empty": (0,3,1,0,1,0), "fixed": (0,3,1,1,1,0),
                "rebind": (0,3,1,1,0,1), "additional": (0,3,1,1,1,1)}
    records = {}
    for name, path in cases.items():
        after = args.work / (name + ".stripped")
        subprocess.run([args.strip, "--strip-debug", "-o", after, path], check=True, capture_output=True)
        after.chmod(0o755)
        pair = [observe(p, src) for p in (path, after)]
        values = tuple(v["guest"] for v in pair) + tuple(
            r["complete_payload_equal"] for v in pair for r in v["programs"])
        records[name] = pair
        assert values == expected[name], (name, values)
    print(json.dumps({"source": SOURCE, "candidate": EDITOR, "upstream": UPSTREAM,
        "strip_version": subprocess.check_output([args.strip, "--version"], text=True).splitlines()[0],
        "request": REQUEST, "cases": records}, indent=2))


if __name__ == "__main__":
    main()
