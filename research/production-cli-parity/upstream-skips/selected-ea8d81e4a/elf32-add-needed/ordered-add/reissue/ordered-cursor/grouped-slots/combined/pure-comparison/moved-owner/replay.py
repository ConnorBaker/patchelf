"""Use the ceeccc32e Main proof tier and its Lean 4.29.1 compiler."""
from pathlib import Path
from hashlib import sha256
import os
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
tier, lean = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    with tarfile.open(here.parent / "sources.tar.gz") as archive:
        data = bytearray(archive.extractfile("witnessed").read())
    assert sha256(data).hexdigest() == "6bdd56a7a451d9e94858903f2bcaae3076ba89cf6860a4959f7e07427bb0c036"
    # Move bar before the two foo rows. The observed physical word stays 116.
    block = data[8008:8032]
    data[8008:8032] = block[16:24] + block[8:16] + block[:8]
    assert sha256(data).hexdigest() == "79531b643dfb2e786fdf790f6f8e3aa0759ddabf1e2bd7de60382d4c35b2f013"
    (root / "input").write_bytes(data)
    p = subprocess.run([lean, "--run", here / "Observe.lean", root / "input", root / "output"],
                       check=True, text=True, capture_output=True, env=dict(os.environ, LEAN_PATH=str(tier)))
    assert p.stdout.splitlines() == [
        "source cell 116 logical survivor 34 tried cell 116",
        "source plan target direct dependency changes an object; alternate target ok",
        "ordinary producer direct dependency changes an object"]
    assert sha256((root / "output").read_bytes()).hexdigest() == "99dc0f7246d2d8549c4f8029bb6363fd216a7ead9f8397ace28858a31ba28183"
    print(p.stdout, end="")
