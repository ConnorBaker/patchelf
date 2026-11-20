"""Hold the upstream layout fixed and vary the two identifiers of its resolution note."""
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(here))
from client import native

sources = json.loads(gzip.decompress((here.parent / "requests.json.gz").read_bytes()))["sources"]
run, editor, scanner, work = [Path(arg).resolve() for arg in sys.argv[1:]]
work.mkdir()
base = json.loads((run / "results.json").read_text())
results = []
for role, result in base.items():
    cached = (run / (role + "-cached")).read_bytes()
    assert hashlib.sha256(cached).hexdigest() == result["cached"]
    name = b".note.nixos.ldcache\x00"
    marker = struct.pack("<I", 0x63a86cb6) + b"NixOS\x00"
    assert cached.count(name) == cached.count(marker) == 1
    for label, rename, retype in (("renamed", True, False), ("retyped", False, True),
                                  ("opaque", True, True)):
        data = bytearray(cached)
        if rename:
            data[data.index(name) + 1] = ord("z")
        if retype:
            data[data.index(marker)] ^= 1
        src = work / f"{role}-{label}"
        src.write_bytes(data)
        dst = work / (src.name + "-out")
        dst.write_bytes(b"sentinel")
        edit = subprocess.run([editor, "--set-rpath", result["request"], "--output", dst, src],
                              capture_output=True, text=True)
        emitted = dst.read_bytes()
        results.append(dict(role=role, label=label, source=hashlib.sha256(data).hexdigest(),
                            status=edit.returncode, diagnostic=edit.stderr,
                            sentinel=emitted == b"sentinel", output=hashlib.sha256(emitted).hexdigest()))
        if edit.returncode == 0:
            destdir = work / (src.name + "-guest")
            destdir.mkdir()
            (destdir / "providers").mkdir()
            provider = Path(sources[role]["provider"])
            (destdir / "providers" / provider.name).symlink_to(provider)
            guest = destdir / Path(sources[role]["path"]).name
            guest.write_bytes(emitted)
            guest.chmod(0o755)
            store = provider.relative_to("/nix/store").parts[0]
            rows = subprocess.check_output([scanner, guest, store], text=True).splitlines()
            results[-1].update(electedReference=store in rows,
                               guest=native(guest, role, provider, Path(sources["cli"]["path"])))
        (work / "identity.json").write_text(json.dumps(results, indent=2) + "\n")
