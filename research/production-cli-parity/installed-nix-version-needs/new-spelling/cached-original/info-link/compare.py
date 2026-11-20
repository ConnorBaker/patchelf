"""Run the cache-bearing library experiment on independent SHF_INFO_LINK and opaque fields."""
import hashlib
import json
import struct
import subprocess
import sys
from pathlib import Path


def sections(data):
    start, = struct.unpack_from("<Q", data, 40)
    stride, count, names = struct.unpack_from("<HHH", data, 58)
    entry = struct.Struct("<II4QII2Q")
    assert data[:6] == b"\x7fELF\x02\x01" and stride == entry.size
    rows = [entry.unpack_from(data, start + stride*i) for i in range(count)]
    pool = rows[names]
    strings = data[pool[4]:pool[4] + pool[5]]
    names = [strings[r[0]:strings.index(0, r[0])].decode() for r in rows]
    return start, stride, rows, names


def field(data):
    _, _, rows, names = sections(data)
    row = rows[names.index(".appinfo")]
    info = row[7]
    return dict(type=row[1], flags=row[2], info=info,
                selected=names[info] if row[2] & 64 and info else None,
                dynsym=names.index(".dynsym"))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fixture(original, flags):
    start, stride, rows, names = sections(original)
    owner = names.index(".comment")
    index = names.index(".dynsym")
    data = bytearray(original)
    pos = start + owner * stride
    shstrndx, = struct.unpack_from("<H", data, 62)
    name = rows[shstrndx][4] + rows[owner][0]
    assert data[name:name+9] == b".comment\0"
    data[name:name+8] = b".appinfo"
    struct.pack_into("<I", data, pos + 4, 0x80000042)
    struct.pack_into("<Q", data, pos + 8, flags)
    struct.pack_into("<I", data, pos + 44, index)
    struct.pack_into("<Q", data, pos + 56, 0)
    return data


if __name__ == "__main__":
    cached, candidate, upstream, out = map(Path, sys.argv[1:])
    out.mkdir()
    case = json.loads((cached/"results.json").read_text())["lib"]
    original = (cached/"lib-cached").read_bytes()
    assert case["cached"] == sha(original)
    results = {}
    for label, flags in (("declared", 64), ("opaque", 0)):
        data = fixture(original, flags)
        src = out / (label + ".so")
        src.write_bytes(data)
        result = dict(original=field(data), source=sha(data), edits={})
        for who, exe in (("candidate", candidate), ("upstream", upstream)):
            dest = out / f"{label}-{who}.so"
            edit = subprocess.run([exe, "--set-rpath", case["request"], "--output", dest, src],
                                  capture_output=True, text=True)
            row = dict(status=edit.returncode, diagnostic=edit.stderr)
            if edit.returncode == 0:
                wire = dest.read_bytes()
                row.update(output=sha(wire), observed=field(wire),
                           requestedPath=(subprocess.check_output([upstream,"--print-rpath",dest],
                                           text=True) == case["request"] + "\n"))
            result["edits"][who] = row
        results[label] = result
    print(json.dumps(results, indent=2))
