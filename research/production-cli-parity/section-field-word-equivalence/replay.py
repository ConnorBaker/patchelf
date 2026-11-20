"""Rebuild the equivalence proof on an exact, already built e3689d9e product."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", required=True, type=Path)
parser.add_argument("--lib", required=True, type=Path)
parser.add_argument("--out", required=True, type=Path)
args = parser.parse_args()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(out), str(args.lib.resolve())))}
research = repo / "research/production-cli-parity/path-insertion"
ordered = (research / "ordered/Ordered.lean").read_text()
# Same production adaptation as path-insertion/source-stage/replay-original.py.
(out / "Ordered.lean").write_text(ordered.replace("import Patchelf.Elf.ClassPlacement\n",
                                                  "import OriginalFields\n", 1))
(out / "OriginalFields.lean").write_bytes((research / "source-stage/OriginalFields.lean").read_bytes())
(out / "WordEquality.lean").write_bytes((here / "WordEquality.lean").read_bytes())
(out / "Previous.lean").write_bytes(subprocess.check_output([sys.executable, here / "previous.py"], cwd=repo))
for module in ("OriginalFields", "Ordered", "WordEquality", "Previous"):
    source = out / f"{module}.lean"
    print(module, len(source.read_text().splitlines()), hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
    subprocess.run([args.lean, "-DwarningAsError=true", "-o", f"{module}.olean", source.name],
                   cwd=out, env=env, check=True)
