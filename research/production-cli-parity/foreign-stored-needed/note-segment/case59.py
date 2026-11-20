"""Rebuild the repository case's shared object, exercise four NOTE variants and read the actual emitted descriptors."""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("production", type=Path)
parser.add_argument("previous", type=Path)
args = parser.parse_args()
project = args.production.resolve()
cli = project / "lean/.lake/build/bin/patchelf"
probe = Path(__file__).resolve().parents[1] / "mapped/Probe.lean"
test = (project / "lean/tests/cases/59-program-path-bytes.sh").read_text()
cut = "        src.write_bytes(b)\n"
assert test.count(cut) == 1
fixture = test[:test.index(cut)] + '''        for delta in (0, 1):
            struct.pack_into('<Q', b, slot+16, va+delta)
            (Path(os.environ['CASE_OUT']) / f'note-{int(overlaps)}-{delta}.so').write_bytes(b)
PY'''
hashfile = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory() as d:
    wd = Path(d)
    subprocess.run(["sh"], input=fixture.encode(), cwd=wd, env={**os.environ, "CASE_OUT":d, "PATCHELF_BIN":str(cli)}, check=True)
    observations = []
    for src in sorted(wd.glob("note-*.so")):
        original = hashfile(src)
        for exe, historical in [(args.previous.resolve(), True), (cli, False)]:
            out = wd/"out"
            out.write_bytes(b"existing destination")
            r = subprocess.run([exe, "--build-resolution-cache", "--set-rpath", "/nix/store/observed-path-0123456789", "--output", out, src], capture_output=True)
            assert hashfile(src) == original
            row = dict(source=src.name, input=original, historical=historical, status=r.returncode, output=hashfile(out))
            if historical and src.name.endswith("-1.so"):
                assert r.returncode == 1 and b"malformed mapped NOTE" in r.stderr and out.read_bytes() == b"existing destination"
            else:
                assert r.returncode == 0, r.stderr
                result=subprocess.check_output(["lake","env","lean","--run",probe,out], cwd=project/"lean",text=True).splitlines()
                assert result[0].endswith(" COUNT 1") and result[1].endswith(" true"),result
                row["note"]=result[1]
            observations.append(row)
    assert len(observations)==8
    print(json.dumps(dict(candidate=hashfile(cli), previous=hashfile(args.previous), observations=observations), indent=2))
