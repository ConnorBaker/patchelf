"""Build the inner source theorem against the editor below the supplied work directory."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
FACTORED = "72045c6360929ef7cb36447b9b4967404b81bee3ab8f24446082431c32472629"
SDK = Path(os.environ.get("LEAN_SDK_BIN", Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))


def environment(work):
    editor = work/"editor"
    paths = [work,editor/".lake/build/lib/lean",editor/"proofs/.lake/build/lib/lean",
             editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]
    return os.environ | {"PATH":str(SDK)+os.pathsep+os.environ["PATH"],"LEAN_PATH":os.pathsep.join(map(str,paths))}


def compile(work: Path, factored: bool):
    work = work.resolve()
    editor = work/"editor"
    env = environment(work)
    def command(*args):
        subprocess.run(args,cwd=work,env=env,check=True)
    if factored:
        assert hashlib.sha256((editor/"Editor/FirstRunpath.lean").read_bytes()).hexdigest() == FACTORED
        shutil.copyfile(HERE/"CallbackPlan.lean",work/"CallbackPlan.lean")
    else:
        runpy.run_path(str(HERE/"SourcePlan.py"))["materialize"](editor,work)
    sources = [ROOT/"research/denotation/first-runpath/joint/storage/Storage.lean",
               ROOT/"research/denotation/first-insertion-shared/meaning/JointWords.lean",
               *(HERE/"observations"/(name+".lean") for name in ["Field","ExportView","RootPath"]),
               work/"CallbackPlan.lean",HERE/"CallbackSource.lean"]
    for src in sources:
        local = work/src.name
        if local != src:
            shutil.copyfile(src,local)
        command("lean","-DwarningAsError=true","-o",src.stem+".olean",src.name)
    command("leanchecker","--fresh","CallbackSource")
    return env


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("work",type=Path)
    p.add_argument("--historical",action="store_true")
    args = p.parse_args()
    compile(args.work,not args.historical)
