"""Build the selected producer and matched comparison on the f8 research parent."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", type=Path, required=True)
parser.add_argument("--parent", type=Path, action="append", required=True)
parser.add_argument("--work", type=Path, required=True)
parser.add_argument("--case", nargs=3, action="append", metavar=("ELF", "REQUEST", "EXPECTED"))
args = parser.parse_args()
here = Path(__file__).resolve().parent
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
sdk = args.sdk.resolve() / "bin"
parents = [p.resolve() for p in args.parent]
env = dict(os.environ, PATH=str(sdk) + os.pathsep + os.environ["PATH"],
           LEAN_PATH=os.pathsep.join(map(str, [work, *parents])))
manifest = json.loads((here / "bindings.json").read_text())

def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

assert digest(sdk / "lean") == manifest["sdkLean"]

for relative, expected in manifest["sources"].items():
    source = here / relative
    assert digest(source) == expected["source"], relative
    direct = subprocess.check_output([sdk / "lean", "--deps", source], env=env, text=True).splitlines()
    actual = {Path(f).name: digest(Path(f)) for f in direct}
    assert actual == expected["imports"], relative
    obj = work / source.with_suffix(".olean").name
    subprocess.run([sdk / "lean", "-DwarningAsError=true", "-o", obj, source.name],
                   cwd=source.parent, env=env, check=True)
    assert digest(obj) == expected["olean"], relative

subprocess.run([sdk / "leanchecker", "ImageCLI", "SourcePlanAgreement"], cwd=work, env=env, check=True)
for case in args.case or []:
    subprocess.run([sdk / "lean", "--run", here / "ImageCLI.lean", *case], env=env, check=True)
