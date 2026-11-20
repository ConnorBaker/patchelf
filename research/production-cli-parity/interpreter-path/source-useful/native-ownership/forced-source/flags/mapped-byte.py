"""Cross an additional file-backed LOAD byte with enrollment as a retained program payload."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("editor", "canonical", "out"):
    parser.add_argument("--" + arg, type=Path, required=True)
options = parser.parse_args()
editor = options.editor.resolve()
base = options.canonical.read_bytes()
def sha(data):
    return hashlib.sha256(data).hexdigest()
assert sha(base) == "6f19dda8a3838ba37b4303e520183982d72230fdffa359671b8c356889f45405"
options.out.mkdir()
row = struct.Struct("<IIQQQQQQ")
added = row.pack(1,4,512,512,512,5,5,16)
report = {"editor":sha(editor.read_bytes()), "canonical":sha(base), "cases":[]}
for enrolled in (False,True):
    for byte in (0,90):
        path = options.out / f"enrolled-{int(enrolled)}-byte-{byte}"
        path.mkdir()
        data = bytearray(base)
        data[275:288] = added[275-232:]
        assert data[275] == 0
        data[275] = byte
        if enrolled:
            row.pack_into(data,64+2*56,0x600000fb,4,275,275,275,17,17,1)
        else:
            assert row.unpack_from(data,64+2*56) == (0x600000fb,4,291,291,291,1,1,1)
        (path / "input.elf").write_bytes(data)
        sentinel = b"OLD DEST"
        (path / "output.elf").write_bytes(sentinel)
        proc = subprocess.run([editor,"--set-interpreter","./jj","--page-size","16","--output","output.elf","input.elf"],
                              cwd=path,capture_output=True)
        out = (path / "output.elf").read_bytes()
        assert (path / "input.elf").read_bytes() == data
        record = {"enrolled":enrolled,"byte":byte,"input":sha(data),"exit":proc.returncode,
                  "stderr":proc.stderr.decode().strip(),"destination":sha(out)}
        if enrolled and byte == 90:
            assert proc.returncode == 1 and out == sentinel
            assert "retained program payload conflicts with an emitted ELF field" in record["stderr"]
        else:
            assert proc.returncode == 0 and out[275] == 0 and out[291] == 0 and len(out) == 712
            assert row.unpack_from(out,64+56) == row.unpack_from(data,64+56) == (1,5,0,0,0,512,512,16)
            assert row.unpack_from(out,64+3*56) == row.unpack(added)
            record.update(mappedByte=out[275],registeredByte=out[291],size=len(out))
        report["cases"].append(record)
print(json.dumps(report,indent=2))
