"""Observe the four object bytes and selected provider in one execution of each ELF."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser()
for arg in ("occurrences", "editor", "qemu", "sysroot", "work"):
    parser.add_argument("--" + arg, type=Path, required=True)
a = parser.parse_args()
a.work.mkdir()
(a.work / "a").symlink_to((a.occurrences / "a").resolve())

def observe(path, eager):
    cmd = [a.qemu, "-L", a.sysroot]
    if eager:
        cmd.extend(["-E", "LD_BIND_NOW=1"])
    proc = subprocess.run([*cmd, path.resolve()], capture_output=True)
    return dict(provider=proc.returncode, object=proc.stdout.hex(), stderr=proc.stderr.decode())

def file_result(path):
    return dict(sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                lazy=observe(path, False), eager=observe(path, True))

rows = {}
for origin in ("same", "shadow"):
    data = bytearray((a.occurrences / (origin + "-provider")).read_bytes())
    # The existing PLT call returns the provider's value in EAX and preserves EBX (GOT).
    assert data[0x202c:0x2031] == bytes.fromhex("e8dfffffff")
    # Save provider result; write four bytes from the object to stdout; exit with saved result.
    body = bytes.fromhex("50 8d 8b") + struct.pack("<i", 0x85a4 - 0xaff4)
    body += bytes.fromhex("b8 04000000 bb 01000000 ba 04000000 cd80 5b b8 01000000 cd80")
    end = 0x2031 + len(body)
    data[0x2031:end] = body
    struct.pack_into("<II", data, 52 + 5 * 32 + 16, end - 0x2000, end - 0x2000)
    struct.pack_into("<I", data, 0x412c + 8 * 40 + 20, end - 0x2020)
    src = a.work / origin
    src.write_bytes(data)
    src.chmod(0o755)
    out = a.work / (origin + ".edited")
    edit = subprocess.run([a.editor, "--replace-needed", "libchoice.so", "other.so",
                           "--output", out, src], capture_output=True)
    expected = data.copy()
    expected[0x5600:0x5620] = data[0x55a0:0x55c0]
    for pos, value in ((0x3f58, 31), (0x6f58, 42), (0x6fc8, 0x8600), (0x5604, 42)):
        struct.pack_into("<I", expected, pos, value)
    witness = a.work / (origin + ".witness")
    witness.write_bytes(expected)
    witness.chmod(0o755)
    assert src.read_bytes() == data
    rows[origin] = dict(source=file_result(src), witness=file_result(witness),
                        status=edit.returncode, stderr=edit.stderr.decode())
    if edit.returncode == 0:
        rows[origin]["emitted"] = file_result(out)
print(json.dumps(dict(editor=hashlib.sha256(a.editor.read_bytes()).hexdigest(), cases=rows), indent=2))
