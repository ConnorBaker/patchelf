"""Bind the archived diagnostic selector to the original production definition by reflexivity."""
import argparse
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for arg in ("product","sdk","out"):
    p.add_argument("--"+arg, type=Path, required=True)
a = p.parse_args()
here, pr, out = Path(__file__).resolve().parent, a.product.resolve(), a.out.resolve()
out.mkdir(parents=True, exist_ok=False)
def git(*args):
    return subprocess.check_output(["git","-C",pr,*args])
assert git("rev-parse","HEAD").decode().strip() == "7542460b78d13a292866e8bec077e867fa9baf2f"
archive = "086f2320:research/lean-api-audits/backing-origin-equivalence/Backing754.lean"
(out/"Backing754.lean").write_bytes(git("show", archive))
body = (here/"SelectedCaller.lean").read_text().split("theorem select_equivalent")[0]
body = body.replace("import Eq", "import Backing754")
(out/"OldSelected.lean").write_text(body +
    "theorem old_selected (n : Nat) : selectBy View.backingWith754 n = select n := by rfl\n"
    "end Patchelf.Elf.StoredNeeded\n")
env = {k:os.environ[k] for k in ("HOME","PATH")}
env["LEAN_PATH"] = os.pathsep.join(map(str,(out,pr/".lake/build/lib/lean",pr/".lake/packages/Cli/.lake/build/lib/lean")))
for name in ("Backing754","OldSelected"):
    subprocess.run([a.sdk.resolve()/"bin/lean","-DwarningAsError=true","-DmaxHeartbeats=200000",
                    "-o",name+".olean",name+".lean"], cwd=out, env=env, check=True)
