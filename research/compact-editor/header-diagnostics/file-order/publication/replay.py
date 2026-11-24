"""Rebuild one measured file-law distribution from its source revision."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import tempfile

packet=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(["git","-C",packet,"rev-parse","--show-toplevel"],text=True).strip())
base="5738d9a6cb3bf873fc59cf5767314215174d5d77"
ref="2b4b49d36b62690860414dd127f567be4f1f3208"
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("variant",choices=["separate","tagged","system"])
choice=parser.parse_args().variant
alias={"separate":"simple","tagged":"tagged","system":"system-native"}[choice]
with tempfile.TemporaryDirectory(prefix="patchelf-file-error-") as temp:
    w=Path(temp)
    def run(*args, cwd=w, env=None, **kwargs):
        return subprocess.run(args,cwd=cwd,env=env,check=True,**kwargs)
    with tempfile.TemporaryFile() as archive:
        run("git","-C",repo,"archive",base,"editor",stdout=archive)
        archive.seek(0)
        run("tar","-x",stdin=archive)
    ed=w/"editor"
    run("lake","build",cwd=ed)
    native=ed/".lake/build/bin/patchelf"
    shutil.copyfile(native,w/"selected");(w/"selected").chmod(0o755)
    upstream=w/"upstream";upstream.mkdir()
    for name in ["patchelf.cc","patchelf.h","elf.h"]:
        with (upstream/name).open("wb") as out:
            run("git","-C",repo,"show",f"{ref}:src/{name}",stdout=out)
    run("c++","-std=c++17","-O0","-D_FILE_OFFSET_BITS=64",upstream/"patchelf.cc","-o",upstream/"patchelf")
    run("git","apply",packet/(choice+".patch"))
    run("lake","build",cwd=ed)
    shutil.copyfile(native,w/alias);(w/alias).chmod(0o755)
    proofs=ed/"proofs"
    run("lake","build",cwd=proofs)
    run("lake","env","leanchecker","--fresh","Audit",cwd=proofs)
    paths=[w,ed/".lake/build/lib/lean",proofs/".lake/build/lib/lean",proofs/".lake/packages/batteries/.lake/build/lib/lean"]
    env=os.environ|{"LEAN_PATH":os.pathsep.join(map(str,paths))}
    if choice!="separate":
        mod="FileErrors" if choice=="tagged" else "SystemFileErrors"
        shutil.copyfile(packet/(mod+".lean"),w/(mod+".lean"))
        run("lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean",env=env)
        run("leanchecker","--fresh",mod,env=env)
    shutil.copyfile(packet/"Embed.lean",w/"Embed.lean")
    run("lean","-DwarningAsError=true","-c","Embed.c","Embed.lean",env=env)
    run("leanc","-O2","Embed.c",packet/"dummy.c",ed/".lake/build/ir/Editor/Output.c.o.export",ed/".lake/build/c/output.o","-o","embed")
    run("python3",packet/"publication.py")
    run("python3",packet/"read_directory.py",alias)
    run("sha256sum",w/"selected",native)
