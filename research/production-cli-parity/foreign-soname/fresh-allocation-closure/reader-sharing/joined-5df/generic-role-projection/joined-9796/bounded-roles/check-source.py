"""Exercise the original-source setter and relocation qualifiers at the first-NUL boundary."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("source", "sdk", "old", "a", "b", "out"):
    parser.add_argument("--" + key, type=lambda x: Path(x).resolve(), required=True)
parser.add_argument("--old-additional-import", action="append", default=[], type=lambda x: Path(x).resolve())
args = parser.parse_args()
source = args.source.read_bytes()
assert hashlib.sha256(source).hexdigest() == "19c133500354c7302365cee7f963626b33d498d6074a7ce351e67d7236d3dc5c"
args.out.mkdir()
sht = struct.unpack_from("<Q", source, 40)[0]
dynamic = sht + 64 * 21
offset, capacity = struct.unpack_from("<QQ", source, dynamic + 24)
strsz, = (p for p in range(offset, offset + capacity, 16) if struct.unpack_from("<Q", source, p)[0] == 10)
report = {}
for width in (1554, 1555, 1556, 1703):
    data = bytearray(source)
    struct.pack_into("<Q", data, strsz + 8, width)
    struct.pack_into("<Q", data, dynamic + 32, 528)
    name = args.out / f"runtime-{width}.elf"
    name.write_bytes(data)
    for policy, stage in (("old", args.old), ("A", args.a), ("B", args.b)):
        for driver in ("OriginalWitness", "RoleWitness"):
            code = stage / "src" / (driver + ".lean")
            if not code.exists():
                code = args.old / "src" / (driver + ".lean")
            paths = [stage / "olean", *(args.old_additional_import if policy == "old" else [])]
            result = subprocess.run([args.sdk / "bin/lean", "--run", code, name, "GLIBCXX_3.4.32"],
                                    env=os.environ | {"LEAN_PATH": os.pathsep.join(map(str, paths))},
                                    cwd=code.parent, capture_output=True, text=True)
            expected = policy == "A" and width == 1703 or policy == "B" and width >= 1555
            assert (result.returncode == 0) == expected, (width, policy, driver, result.stderr)
            assert "stored index 1540" in result.stdout if expected else "uncaught exception:" in result.stderr
            report[f"{policy}/{width}/{driver}"] = dict(status=result.returncode, stdout=result.stdout, stderr=result.stderr)
    assert name.read_bytes() == data
(args.out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
