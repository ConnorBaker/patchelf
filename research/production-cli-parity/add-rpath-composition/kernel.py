"""Replay the operation laws against the exact selected operation extracted from Git."""
from hashlib import sha256
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
COMMIT = "92d3438f49baacc790ba956b413263961a70aa20"
MODULE = "lean/Patchelf/CLI.lean"
BLOB = "7d8cfa304c0730ad9a955e0d316a0e916b88b825"
SDK = "e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b"

def replay(repo, sdk):
    def git(*args):
        return subprocess.check_output(["git","-C",repo,*args])
    assert git("rev-parse",COMMIT+":"+MODULE).decode().strip()==BLOB
    assert sha256((sdk/"lean").read_bytes()).hexdigest()==SDK
    full=git("cat-file","blob",BLOB)
    start=b"def appendPathComponent "
    assert full.count(start)==1 and b"namespace Patchelf.CLI\n" in full
    body=full[full.index(start):].split(b"\n\n",1)[0]+b"\n"
    with tempfile.TemporaryDirectory(prefix="patchelf-add-rpath-law-") as raw:
        d=Path(raw)
        (d/"Patchelf").mkdir()
        (d/"Patchelf/CLI.lean").write_bytes(b"namespace Patchelf.CLI\n"+body+b"end Patchelf.CLI\n")
        shutil.copyfile(HERE/"Operation.lean",d/"Operation.lean")
        env=dict(os.environ,LEAN_PATH=raw,PATH=str(sdk)+os.pathsep+os.environ["PATH"])
        def run(*cmd):
            subprocess.run(cmd,cwd=d,env=env,check=True)
        for module in ["Patchelf/CLI","Operation"]:
            run(sdk/"lean","-DwarningAsError=true","-o",module+".olean",module+".lean")
        run(sdk/"leanchecker","Patchelf.CLI","Operation")
        (d/"Audit.lean").write_text("""import Operation
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  let some i := env.getModuleIdx? `Operation | throwError "missing module"
  let mut count := 0
  for (name, _) in env.constants.toList do
    if env.getModuleIdxFor? name == some i then
      let a ← Lean.collectAxioms name
      unless a.all (fun x => #[``propext, ``Quot.sound, ``Classical.choice].contains x) do
        throwError "{name} has additional axioms {a}"
      count := count + 1
  logInfo m!"audited {count} declarations"
""")
        run(sdk/"lean","-DwarningAsError=true","Audit.lean")
        print("selected CLI Git blob",BLOB,"extracted definition SHA-256",sha256(body).hexdigest())

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repo",type=Path)
    ap.add_argument("sdk_bin",type=Path)
    arg=ap.parse_args()
    replay(arg.repo.resolve(),arg.sdk_bin.resolve())
