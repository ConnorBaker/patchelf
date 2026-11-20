"""Verify the two actual program-role NOTE observations across an ordinary GNU provider repair."""
import argparse
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for name in ("source", "work", "editor", "qemu", "sysroot", "lake", "lean"):
    p.add_argument("--" + name, type=Path, required=True)
p.add_argument("--chain-gap", choices=("equal", "different"), help="Supply a stored replacement chain with a four-byte gap before its auxiliary")
p.add_argument("--with-storage", action="store_true", help="Also test a stored, adjacent replacement header and auxiliary")
a = p.parse_args()
a.work.mkdir(exist_ok=False)
(a.work / "a").symlink_to(a.source.resolve().parent / "a")

def write(f, data):
    f.write_bytes(data)
    f.chmod(0o755)

def guest(f):
    return subprocess.run([a.qemu, "-L", a.sysroot, f], capture_output=True, env={"PATH": "/usr/bin:/bin", "LC_ALL": "C"}, timeout=20).returncode

def observe(before, after):
    return subprocess.check_output([a.lake, "env", "lean", "--run", Path(__file__).with_name("NoteChange.lean"),
                                    before, after], cwd=a.lean).decode().strip()

records = []
cases = [(False, False, False), (True, True, False), (True, False, False)]
if a.with_storage:
    cases.extend([(True, True, True), (True, False, True)])
for covered, nominal, stored in cases:
    label = f"covered-{int(covered)}-nominal-{int(nominal)}"
    if stored:
        label += "-stored"
    data = bytearray(a.source.read_bytes())
    if covered:
        struct.pack_into("<II", data, 52 + 3 * 32 + 16, 0x680, 0x680)
    struct.pack_into("<8I", data, 52 + 9 * 32, 4, 0x5590 if nominal else 0x5890,
                     0x8590, 0x8590, 32, 32, 4, 4)
    struct.pack_into("<III4s", data, 0x5590, 4, 16, 0x1234, b"ABC\0")
    src, out, alternative = [a.work / (label + k) for k in (".source", ".output", ".witness")]
    if stored:
        data[0x5600:0x5620] = data[0x55a0:0x55c0]
        struct.pack_into("<I", data, 0x5604, 42)
    if a.chain_gap:
        # One header and one auxiliary, linked by an offset relative to the header.
        assert struct.unpack_from("<II", data, 0x55a8) == (16, 0)
        aux = bytes(data[0x55b0:0x55c0])
        struct.pack_into("<I", data, 0x55a8, 20)
        data[0x55b0:0x55b4] = b"src!"
        data[0x55b4:0x55c4] = aux
        data[0x5600:0x5624] = data[0x55a0:0x55c4]
        struct.pack_into("<I", data, 0x5604, 42)
        if a.chain_gap == "different":
            data[0x5610:0x5614] = b"dst!"
    write(src, data)
    sentinel = b"destination sentinel"
    write(out, sentinel)
    result = subprocess.run([a.editor, "--replace-needed", "libchoice.so", "other.so",
                             "--output", out, src], capture_output=True)
    assert src.read_bytes() == data
    if not a.chain_gap and not stored:
        assert data[0x5600:0x5620] == bytes(32)
        data[0x5600:0x5620] = data[0x55a0:0x55c0]
    for pos, val in [(0x3f58, 31), (0x6f58, 42), (0x6fc8, 0x8600), (0x5604, 42)]:
        struct.pack_into("<I", data, pos, val)
    write(alternative, data)
    row = dict(label=label, source=guest(src), status=result.returncode, error=result.stderr.decode(),
               sentinel=out.read_bytes() == sentinel, witness=guest(alternative), witness_notes=observe(src, alternative))
    if result.returncode == 0:
        row.update(edited=guest(out), output_notes=observe(src, out))
    if a.with_storage and result.returncode == 0:
        emitted = out.read_bytes()
        row.update(version_pointer=struct.unpack_from("<I", emitted, 0x6fc8)[0],
                   matches_witness=emitted == alternative.read_bytes())
    if a.chain_gap:
        for target in ([alternative, out] if result.returncode == 0 else [alternative]):
            subprocess.run([a.lake, "env", "lean", "--run", Path(__file__).with_name("ChainBinding.lean"),
                            src, target], cwd=a.lean, check=True)
        row["witness_version_check"] = "pass"
        row["witness_changed_bytes"] = [i for i, (x,y) in enumerate(zip(src.read_bytes(),data)) if x != y]
    records.append(row)
print(json.dumps(records, indent=2))
