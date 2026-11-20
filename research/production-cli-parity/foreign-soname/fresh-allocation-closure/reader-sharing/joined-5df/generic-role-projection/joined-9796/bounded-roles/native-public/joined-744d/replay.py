#!/usr/bin/env python3
"""Apply the 744d proof and exact bindings to the preceding B replay."""
import gzip
import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

def main():
    packet = Path(__file__).resolve().parent
    baseline = packet.parent
    data = (baseline / "proofs.tar.gz").read_bytes()
    manifest = json.loads(gzip.decompress((packet / "sources.json.gz").read_bytes()))
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        shutil.copyfile(baseline / "replay.py", work / "replay.py")
        shutil.copyfile(packet / "sources.json.gz", work / "sources.json.gz")
        entries = set()
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as old, tarfile.open(work / "proofs.tar.gz", "w:gz") as new:
            for member in old:
                name = member.name.removesuffix(".lean")
                source = (packet / "NativeSetFile.lean").read_bytes() if name == "NativeSetFile" else old.extractfile(member).read()
                if hashlib.sha256(source).hexdigest() != manifest[name]["source"]:
                    raise ValueError(name + " source mismatch")
                member.size = len(source)
                new.addfile(member, io.BytesIO(source))
                entries.add(name)
        if entries != {name for name, record in manifest.items() if record["owner"] == "research"}:
            raise ValueError("research source roster mismatch")
        subprocess.run([sys.executable, work / "replay.py", *sys.argv[1:]], check=True)

if __name__ == "__main__":
    main()
