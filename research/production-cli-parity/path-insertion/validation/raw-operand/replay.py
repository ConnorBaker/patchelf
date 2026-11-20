"""Replay using the sealed parent Lean module directory and matching project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for arg in ("lean", "oleans", "project", "input"):
    p.add_argument("--" + arg, required=True, type=Path)
args = p.parse_args()
here = Path(__file__).resolve().parent
lean, parent_oleans, project, source = (x.resolve() for x in vars(args).values())
cli = project / ".lake/build/bin/patchelf"
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix="raw-operand-") as directory:
    out = Path(directory)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [
        out, parent_oleans, project / ".lake/build/lib/lean",
        project / ".lake/packages/Cli/.lake/build/lib/lean"]))}
    checked = [lean, "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-j1"]
    for name in ["ReachedOperand", "ParsedAt", "RawPublic", "RawCertificate"]:
        shutil.copyfile(here / (name + ".lean"), out / (name + ".lean"))
        subprocess.run([*checked, "-o", name+".olean", name+".lean"], cwd=out, env=env, check=True)
    shutil.copyfile(source, out / "input.elf")
    (out / "Verify.lean").write_text('''import RawCertificate
open Patchelf.Research.RawCertificate
#print axioms Effect.main_at
#eval show IO Unit from do
  let src ← IO.FS.readBinFile "input.elf"
  for (name,bytes) in [("invalid",ByteArray.mk #[122,255]),("replacement","z�".toUTF8)] do
    let out ← IO.ofExcept (sample src bytes)
    IO.FS.writeBinFile (name ++ ".cert") out.val
''')
    subprocess.run([*checked, "Verify.lean"], cwd=out, env=env, check=True)
    results=[]
    for name, raw in [("invalid", b"z\xff"), ("replacement","z�".encode())]:
        dest=out / (name+".public")
        subprocess.run([cli,b"--set-rpath",raw,b"--output",dest,b"input.elf"], cwd=out, check=True)
        printing=subprocess.check_output([cli,b"--print-rpath",dest],cwd=out)
        cert=out / (name+".cert")
        if dest.read_bytes()!=cert.read_bytes() or printing!=raw+b"\n":
            raise ValueError("CLI output or raw RUNPATH differs")
        results.append(dict(operand=raw.hex(),elf=sha(dest),printed=printing.hex(),size=dest.stat().st_size))
    print(json.dumps(dict(source=sha(source),cli=sha(cli),rows=results),indent=2))
