"""Place one exported byte in a path slot or the tag that would change to RPATH."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sources, editor, output = (Path(arg).resolve() for arg in sys.argv[1:])
output.mkdir()
for name in ("providers", "old", "new"):
    (output / name).symlink_to(sources / name)
original = (sources / "agreed-00.so").read_bytes()
path_start = 0xA00 + 69
old = b"$ORIGIN/old:".ljust(41, b"z")


def sections(data):
    start = struct.unpack_from("<Q", data, 40)[0]
    count = struct.unpack_from("<H", data, 60)[0]
    return [struct.unpack_from("<II4QII2Q", data, start + 64 * i) for i in range(count)]


def dependencies(data, table):
    for offset in range(table[4], table[4] + table[5], 16):
        tag, value = struct.unpack_from("<QQ", data, offset)
        if tag == 0:
            break
        yield offset, tag, value


def observe(path):
    snippet = ('import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);'
               'print(d.answer(),ctypes.c_ubyte.in_dll(d,"second_need").value)')
    p = subprocess.run([sys.executable, "-c", snippet, path], capture_output=True, text=True)
    return [p.returncode, p.stdout.strip(), p.stderr]


headers = sections(original)
dynamic_index = next(i for i, s in enumerate(headers) if s[1] == 6)
dynamic = headers[dynamic_index]
tag_offset = next(offset for offset, tag, _ in dependencies(original, dynamic) if tag == 29)
results = {}
for label, displacement in (("last",16), ("nul",17), ("next",18), ("oldnul",41),
                            ("tag",0), ("tag-high",1)):
    is_tag = label.startswith("tag")
    pos = (tag_offset if is_tag else path_start) + displacement
    owner = dynamic_index if is_tag else 5
    value = headers[owner][3] + pos - headers[owner][4]
    data = bytearray(original)
    data[path_start:path_start + 42] = old + bytes(1)
    for table in (s for s in headers if s[1] in (2, 11)):
        names = headers[table[6]]
        strings = data[names[4]:names[4] + names[5]]
        for entry in range(table[4], table[4] + table[5], 24):
            index = struct.unpack_from("<I", data, entry)[0]
            if strings[index:strings.index(0, index)] == b"second_need":
                struct.pack_into("<BBHQQ", data, entry + 4, 0x11, 0, owner, value, 1)
    source = output / f"{label}.so"
    source.write_bytes(data)
    source_guest = observe(source)
    assert source_guest == [0, f"35 {data[pos]}", ""]
    for mode in (("run","force","abi","print") if is_tag else ("run",)):
        for length in ((17,41,42) if label == "oldnul" else (17,)):
            req = "$ORIGIN/providers" + (":" + "z" * (length - 18) if length > 17 else "")
            dest = output / f"{label}-{mode}-{length}.so"
            dest.write_bytes(b"sentinel")
            flags = [] if mode == "run" else ["--force-rpath"]
            if mode == "abi":
                flags += ["--set-os-abi", "Linux"]
            if mode == "print":
                flags += ["--print-needed"]
            p = subprocess.run([editor, *flags, "--set-rpath", req, "--output", dest, source],
                               capture_output=True, text=True)
            key = f"{label}-{mode}" if is_tag else f"{label}{length}"
            row = {"source": hashlib.sha256(data).hexdigest(), "position": displacement,
                   "request": req, "sourceGuest": source_guest, "status": p.returncode,
                   "stdout": p.stdout, "stderr": p.stderr}
            if is_tag:
                row["tagFile"] = tag_offset
            if p.returncode == 0:
                emitted = dest.read_bytes()
                sh = sections(emitted)
                dyn = next(s for s in sh if s[1] == 6)
                pool_section = sh[dyn[6]]
                start, size = pool_section[4:6]
                strings = emitted[start:start + size]
                index = next(i for _,t,i in dependencies(emitted,dyn) if t in (15,29))
                row.update(guest=observe(dest), index=index, path=strings[index:strings.index(0,index)].decode(),
                           sha=hashlib.sha256(emitted).hexdigest(), oldWindow=strings[69:111].hex())
            else:
                row["sentinel"] = dest.read_bytes() == b"sentinel"
            results[key] = row
(output / "report.json").write_text(json.dumps(results, indent=2))
