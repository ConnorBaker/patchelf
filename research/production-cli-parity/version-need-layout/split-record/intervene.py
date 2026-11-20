"""Discriminate the mapped name index from the same field at the affine file offset."""
import json
from pathlib import Path
import struct
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=False)
(out / "new").symlink_to(root / "new", target_is_directory=True)
rows = []
pairs = []
for address in (0x60000, 0x100000000):
    for cut in (4, 8):
        suffix = f"addr-{address:x}-cut-{cut}-gap-65536"
        target = root / f"target-{suffix}.so"
        data = target.read_bytes()
        tail = data[0x40000:0x40000 + 16 - cut]
        for which, location in (("affine", 0x30000), ("mapped", 0x40000)):
            b = bytearray(data)
            b[0x30000:0x30000 + len(tail)] = tail
            struct.pack_into("<I", b, location + 8 - cut, 0)
            f = out / f"{suffix}-{which}.so"
            f.write_bytes(b)
            cmd = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())"
            r = subprocess.run([sys.executable, "-c", cmd, f], capture_output=True, text=True)
            rows.append(dict(address=hex(address), cut=cut, changed_word=which, rc=r.returncode,
                             result=r.stdout.strip(), missing_version="not found (required by" in r.stderr))
            pairs.append("\t".join((f.stem, str(root / f"{suffix}.so"), str(f))))
(out / "pairs.tsv").write_text("\n".join(pairs) + "\n")
print(json.dumps(rows, indent=2))
