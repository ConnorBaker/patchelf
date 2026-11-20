"""Exercise a linked provider whose actual spelling requires the obsolete reference."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for name in ("matched", "editor", "lean", "imports", "probe"):
    p.add_argument("--" + name, required=True)
a = p.parse_args()
def sha(b):
    return hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    b = bytearray(Path(a.matched).read_bytes())
    assert sha(b) == "2c20e0a7b66c209e4e8e533618e8d9afb3f569218c8122a23cf1c765bf4f39e8"
    sht = struct.unpack_from("<Q", b, 40)[0]
    # Numeric link 20 still names a string table; the alternate pool now
    # overlaps the original spelling at a different index. Its first and last bytes are NUL.
    struct.pack_into("<QQ", b, sht + 20 * 64 + 24, 2609, 107)
    assert b[2609] == 0 == b[2715]
    old_name = b[2609 + 31:].split(b"\0", 1)[0]
    assert b"sdfjjsa4m5m5pddbg7qqd7zymszfpnm3" in old_name and b[2646] == ord(":")
    src, dst = d / "original.so", d / "destination.so"
    src.write_bytes(b)
    import os
    lo = subprocess.run([a.lean,"--run",a.probe,src,d/"impossible"],
        env=dict(os.environ,LEAN_PATH=a.imports),capture_output=True,text=True)
    assert lo.returncode and "versioned spelling shares changed bytes" in lo.stderr + lo.stdout
    dst.write_bytes(b"sentinel")
    full = subprocess.run([a.editor,"--force-rpath","--set-rpath","$ORIGIN/providers",
        "--output",dst,src],capture_output=True,text=True)
    assert full.returncode and dst.read_bytes() == b"sentinel" and src.read_bytes()==b
    print(json.dumps(dict(source=sha(b),linkedProvider=old_name.decode(),
        oldByteAt2646=b[2646],requiredByteAt2646=0,lower=lo.stderr.strip(),
        ordinary=full.stderr.strip(),destination=dst.read_text()), indent=2))
