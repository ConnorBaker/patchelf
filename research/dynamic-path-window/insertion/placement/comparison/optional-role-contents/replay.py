"""Exercise optional RELA-role contents on the pinned native AArch64 NOW source."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("source", "lib", "out", "lake", "mathlib", "imports"):
    parser.add_argument("--" + key, required=True, type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
original = args.source.read_bytes()
assert hashlib.sha256(original).hexdigest() == "1e4aa55f66d8df5e95a192e303f9ece7f045964c91cac6b36e5f775041c3f24b"
args.out.mkdir(parents=True, exist_ok=False)
files = [args.source.resolve()]
dynamic = {tag: at for at in range(0xfdc8, 0xfdc8 + 448, 16)
           for tag, in [struct.unpack_from("<Q", original, at)]}
for case in ("shift", "absent", "empty", "incomplete", "partial", "coincident"):
    data = bytearray(original)
    if case == "shift":
        source, = struct.unpack_from("<Q", data, dynamic[23] + 8)
        target = source + 192
        data[target:target + 144] = original[source:source + 144]
        struct.pack_into("<Q", data, dynamic[23] + 8, target)
    elif case in ("absent", "incomplete"):
        for tag in ((23, 2, 20) if case == "absent" else (2,)):
            struct.pack_into("<Q", data, dynamic[tag], tag + 0x60000200)
    elif case == "coincident":
        for dst, src in ((23, 7), (2, 8)):
            data[dynamic[dst] + 8:dynamic[dst] + 16] = original[dynamic[src] + 8:dynamic[src] + 16]
    else:
        struct.pack_into("<Q", data, dynamic[2] + 8, 0 if case == "empty" else 143)
    path = (args.out / case).resolve()
    path.write_bytes(data)
    files.append(path)
    if case == "shift":
        path.chmod(0o755)
        for eager in (False, True):
            env = {"PATH": "/usr/bin:/bin", "LD_LIBRARY_PATH": str(args.lib.resolve())}
            if eager:
                env["LD_BIND_NOW"] = "1"
            assert subprocess.run([path], env=env).returncode == 22
result = subprocess.run([args.lake.resolve(), "env", "lean", "-DwarningAsError=true", "--run",
                         here / "RawRolesMain.lean", *files], cwd=args.mathlib,
                        env=dict(os.environ, LEAN_PATH=str(args.imports.resolve())),
                        capture_output=True, text=True, check=True)
text = result.stdout
for index, path in enumerate(files):
    text = text.replace(str(path), "original" if index == 0 else path.name)
expected = (here / "readback.txt").read_text()
assert text == expected, text
print(text)
