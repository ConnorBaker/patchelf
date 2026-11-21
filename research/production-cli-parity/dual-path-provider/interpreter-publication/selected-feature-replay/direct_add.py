"""Replay the five selected ADD source families on the 027b normal executable."""
from pathlib import Path
import gzip
import io
import json
import subprocess
import sys
import tarfile
import tempfile
from replay import digest, tracked, LOCATION, GROUP, EDITORS

expected = json.loads(gzip.decompress(tracked(f"{GROUP}:{LOCATION}/add-native.json.gz")))["commands"]
records = {}
with tempfile.TemporaryDirectory() as td, tarfile.open(fileobj=io.BytesIO(tracked(f"{GROUP}:{LOCATION}/add-inputs.tar.gz"))) as archive:
    stage = Path(td)
    tool = stage/"patchelf"
    with tool.open("wb") as f:
        subprocess.run(["zstd", "-dcq", Path(sys.argv[1])/EDITORS["027"]/"patchelf.zst"], stdout=f, check=True)
    assert digest(tool) == EDITORS["027"]
    tool.chmod(0o755)
    for label, old in expected.items():
        if not label.endswith("/candidate") or "argv" not in old:
            continue
        args = old["argv"]
        src = stage/args[-1]
        src.write_bytes(archive.extractfile("files/"+src.name).read())
        dst = stage/"out"
        dst.write_bytes(b"SENTINEL")
        dst.chmod(0o640)
        result = subprocess.run([tool, *args[:args.index("--output")], "--output", dst, src], capture_output=True)
        row = dict(source=digest(src), output=digest(dst), status=result.returncode,
                   stdout=result.stdout.hex(), stderr=result.stderr.hex(), mode=oct(dst.stat().st_mode & 0o777))
        assert all(old[key] == value for key, value in row.items()), (label, row)
        records[label] = row
assert len(records) == 25
Path(sys.argv[2]).write_bytes(gzip.compress(json.dumps(records, sort_keys=True).encode(), mtime=0))
