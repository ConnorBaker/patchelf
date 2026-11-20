"""Check the actual elected object observations on four source-pinned AArch64 DSOs."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "lib", "editor"):
    parser.add_argument("--"+name, required=True, type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
research = here.parents[1]
fixtures = research / "production-cli-parity/runtime-path-stop"
variant = fixtures / "counted-slot-refutation/runtime-section/replay.py"
expected = {
    "p1m0": "9ddf300795a2abf0b8c55cfe423de6e7aa141f3397b0b0cf9366347096ae4781",
    "backed": "0870a7bf65f45dc7e5727093e455a285a1557a21c171fe6c5dd6340b56c6d7ee",
    "nobits": "2a4dcbb275fa36979d979115cb187906344162d920809c9f52a20ee7b7b632db",
    "nonalloc": "538f9a666c258447ed9820bee73d53097c87c74bca6f702acb7110037572c445",
}
with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    with tarfile.open(fixtures / "counted-path-request/sources.tar.gz") as archive:
        (root/"p1m0.so").write_bytes(archive.extractfile("p1m0.so").read())
    subprocess.run(["python3",variant,args.editor.resolve(),root/"cases"],stdout=subprocess.DEVNULL,check=True)
    sources = [root/"p1m0.so"] + [root/"cases"/(key+".so") for key in list(expected)[1:]]
    for src in sources:
        assert hashlib.sha256(src.read_bytes()).hexdigest() == expected[src.stem], src
    env = dict(os.environ, LEAN_PATH=str(args.lib.resolve()))
    proc = subprocess.run([args.sdk.resolve()/"bin/lean","--run",here/"Inspect.lean",*sources],
        check=True,env=env,text=True,capture_output=True)
    lines = proc.stdout.splitlines()
    assert len(lines)==len(sources), proc.stdout
    for idx, (src,line) in enumerate(zip(sources,lines)):
        n = int(idx != 0)
        assert "vacant=true markers=[]" in line
        assert f"useful-objects={str(n == 0).lower()}" in line
        assert f"mapped-counts=[(8192, [{n}, {n}]), (4096, [{n}, {n}])]" in line
        print(src.name, line.split(": ",1)[1])
