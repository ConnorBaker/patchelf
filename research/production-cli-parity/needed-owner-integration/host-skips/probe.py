"""Observe the startup program table in qemu-user on one frozen ELF input."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser()
for key in ("candidate", "upstream", "qemu", "sysroot", "assembler", "linker", "work"):
    parser.add_argument("--" + key, type=Path, required=True)
a = parser.parse_args()
a.work.mkdir()
here = Path(__file__).parent
elf = a.work / "source"
elf.write_bytes(gzip.decompress((here / "lld-input.elf.gz").read_bytes()))
elf.chmod(0o755)
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
request = "/lib/" + "r" * 200
for label, editor in [("candidate", a.candidate), ("upstream", a.upstream)]:
    subprocess.run([editor, "--set-rpath", request, "--output", a.work / label, elf], check=True)
# Change only the output table's file origin and copy the final LOAD's file bytes.
candidate = a.work / "candidate"
image = bytearray(candidate.read_bytes())
offset = struct.unpack_from("<Q", image, 32)[0]
size, count = struct.unpack_from("<HH", image, 54)
assert size == 56
rows = list(struct.iter_unpack("<IIQQQQQQ", image[offset:offset + count * size]))
header, = [p for p in rows if p[0] == 6]
page_size = 4096  # The guest and frozen image use 4 KiB pages.
image_base = min(p[3] // page_size * page_size for p in rows if p[0] == 1)
destination = header[3] - image_base
if destination > offset:
    assert header[2] == offset
    owner, = [p for p in rows if p[0] == 1 and p[2] == offset and p[3] == header[3]]
    payload = image[offset:]
    assert len(payload) >= owner[5]
    image.extend(bytes(max(0, destination - len(image))))
    image[destination:destination + len(payload)] = payload
    struct.pack_into("<Q", image, 32, destination)
    for i, p in enumerate(rows):
        if p in [header, owner]:
            struct.pack_into("<Q", image, destination + size*i + 8, destination)
    repaired = a.work / "repaired"
    repaired.write_bytes(image)
    repaired.chmod(0o755)

probe = a.work / "probe-root/lib64/ld-linux-x86-64.so.2"
probe.parent.mkdir(parents=True)
obj = a.work / "aux.o"
subprocess.run([a.assembler, here / "aux.S", "-o", obj], check=True)
subprocess.run([a.linker, "-pie", "--no-dynamic-linker", obj, "-o", probe], check=True)
loader = a.sysroot / "lib/ld-linux-x86-64.so.2"
result = {"sha256": {name: digest(path) for name, path in [
    ("candidate", a.candidate), ("C", a.upstream), ("qemu", a.qemu), ("loader", loader)]}, "cases": {}}
for key in ("source", "upstream", "candidate", "repaired"):
    path = a.work / key
    if not path.exists():
        continue
    def run(sysroot, *args):
        return subprocess.run([a.qemu, "-L", sysroot, *args], capture_output=True, timeout=30)
    aux = run(probe.parent.parent, path)
    assert aux.returncode == 0 and len(aux.stdout) == 128
    record = {"file": digest(path), "AT_PHDR": int.from_bytes(aux.stdout[:8], "little"),
              "bytes_at_AT_PHDR": aux.stdout[8:].hex()}
    for route, proc in [("ordinary", run(a.sysroot, path)),
                        ("explicit", run(a.sysroot, loader, "--library-path", a.sysroot / "lib", path))]:
        record[route] = {"status": proc.returncode, "stdout": proc.stdout.hex(), "stderr": proc.stderr.hex()}
    result["cases"][key] = record
(a.work / "report.json").write_text(json.dumps(result, indent=2) + "\n")
