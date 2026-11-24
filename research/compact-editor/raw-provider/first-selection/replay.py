"""Re-elaborate the ordinary reader and the two proofs in a disposable directory."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = "7dbec484bdc6dd670318a3cdd3f093822ccd4549"

def run(args, work, **opts):
    return subprocess.run(args, cwd=work, check=True, **opts)

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--split", action="store_true", help="use the alternative raw byte splitter")
    cli.add_argument("--math-path", help="pinned Mathlib and dependency LEAN_PATH for Lean 4.29.1")
    cli.add_argument("--native", type=Path, help="original selected native file for package comparison")
    cli.add_argument("--kernel", action="store_true", help="also check the imported declarations afresh")
    a = cli.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True)
    core = "version 4.36.0-rc2" in version
    if not core and ("version 4.29.1" not in version or not a.math_path):
        cli.error("run on 4.29.1 with --math-path or 4.36.0-rc2 with core alone")
    with tempfile.TemporaryDirectory(prefix="first-provider-replay-") as tmp:
        work = Path(tmp)
        (work/"Editor").mkdir()
        impl = work/"Editor/SearchPath.lean"
        impl.write_bytes(subprocess.check_output(["git","show",BASE+":editor/Editor/SearchPath.lean"],cwd=HERE))
        for name in ["First.lean","Read.lean"]:
            shutil.copyfile(HERE/name, work/name)
        for patch in (["split.patch"] if a.split else []) + (["core.patch"] if core else []):
            with (HERE/patch).open("rb") as inp:
                run(["patch","--fuzz=0","-p1"], work, stdin=inp)
        if core and a.split:
            impl.write_text(impl.read_text().replace("import Batteries.Data.List.Basic","import Init.Data.List.SplitOn.Basic"))
        library = [tmp] + ([] if core else a.math_path.split(os.pathsep))
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(library))
        for name in ["Editor/SearchPath","First","Read"]:
            run(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000",
                 "-o",name+".olean",name+".lean"], work, env=env)
        audit = work/"Audit.lean"
        audit.write_text("import Read\n#print axioms FirstProvider.first_shrink\n")
        run(["lean",audit],work,env=env)
        if a.kernel:
            run(["leanchecker","--fresh","Read"],work,env=env)
        if a.native:
            run(["python3",HERE/"package.py",a.native.resolve(),HERE/"Check.lean"],work,env=env)

if __name__ == "__main__":
    main()
