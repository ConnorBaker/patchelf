"""Run three independent observation discriminators on the replay's assembled import tree."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

args = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "product", "build", "out"):
    args.add_argument("--" + name, type=Path, required=True)
a = args.parse_args()
sdk, product, build, out = (p.resolve() for p in (a.sdk, a.product, a.build, a.out))
out.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent
fixtures = here.parent / "original-occurrence-success" / "fixtures"
lib = product / "lean/.lake/build/lib/lean"
cli = product / "lean/.lake/packages/Cli/.lake/build/lib/lean"
env = {"PATH": str(sdk) + os.pathsep + os.environ["PATH"], "HOME": os.environ["HOME"],
       "LEAN_PATH": os.pathsep.join(map(str, (build, lib, cli)))}

def run(source, expected, *args, execute=True):
    cmd = [sdk / "lean", "-j1", "-DwarningAsError=true"]
    if execute:
        cmd.append("--run")
    result = subprocess.run([*cmd, here / source, *args], cwd=out, env=env, text=True,
                            check=True, capture_output=True).stdout
    if result.strip() != (here / expected).read_text().strip():
        raise ValueError(result)
    print(result, end="")

for name, spec in json.loads((here / "object-scope/patches.json").read_text()).items():
    data = bytearray(gzip.decompress((fixtures / spec["source"]).read_bytes()))
    assert hashlib.sha256(data).hexdigest() == spec["sourceSha"]
    for idx, old, new in spec["changes"]:
        assert data[idx] == old
        data[idx] = new
    assert hashlib.sha256(data).hexdigest() == spec["resultSha"]
    (out / name).write_bytes(data)

run("object-scope/ObjectControl.lean", "object-scope/obj.log", "obj")
run("object-scope/TestShadowIdentity.lean", "object-scope/TestShadowIdentity.log", execute=False)
(out / "source").write_bytes(gzip.decompress((fixtures / "count-one.elf.gz").read_bytes()))
subprocess.run([sys.executable, here / "cache-distinction/relabel.py", out / "source", out / "alias"], check=True)
run("cache-distinction/Alias.lean", "cache-distinction/alias.log", "source", "alias")

query = out / "CheckRefusal.lean"
query.write_text(
    'import WritePublic136\n#eval show IO Unit from do\n'
    '  try\n    VersionWord.Joint.writePublic136 "input.elf" "out"\n    IO.println "accepted"\n'
    '  catch err => IO.println (toString err)\n'
)
sentinel = b"preserved"
for name, diagnostic in {
        "operative": "expected two effective original dependency names",
        "zero": "expected two effective original dependency names",
        "version-alias": "symbol or relocation resource conflict"}.items():
    (out / "input.elf").write_bytes(gzip.decompress((fixtures / (name + ".elf.gz")).read_bytes()))
    (out / "out").write_bytes(sentinel)
    result = subprocess.check_output([sdk / "lean", "-j1", query], env=env, cwd=out, text=True).strip()
    if result != diagnostic or (out / "out").read_bytes() != sentinel:
        raise ValueError((name, result))
    print(f"{name}: {result}, destination preserved")
