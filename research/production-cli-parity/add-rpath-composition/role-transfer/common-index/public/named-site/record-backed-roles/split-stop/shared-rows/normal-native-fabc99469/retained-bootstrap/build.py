"""Compile the comparison in a disposable VM prefix; optionally reuse the exact authenticated donor."""
import argparse
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess as sp
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p/".git").exists())
SDK = Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin"
PIN = json.loads((HERE.parent/"source.json").read_text())
NATIVE = json.loads((HERE.parent/"archive.json").read_text())
FROZEN = json.load(gzip.open(HERE/"bindings.json.gz"))
SUFFIXES = (".olean",".olean.server",".olean.private",".ir")
CHANGED = ["Patchelf.Elf.BootstrapPrefix","Patchelf.CLI.Flags","Patchelf.Main"]


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def git_src(repo, ref, filename):
    return sp.check_output(["git","-C",repo,"show",f"{ref}:{filename}"])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdk",type=Path,default=SDK)
    parser.add_argument("--donor",type=Path,help="source + four facets in recorded flat original VM prefix")
    parser.add_argument("--cli",type=Path,default=REPO/"lean/.lake/packages/Cli")
    parser.add_argument("--native",type=Path,help="previously extracted fabc native")
    args=parser.parse_args()
    lean=args.sdk/"lean"
    assert sha(lean)==PIN["sdk"]["leanSHA"]
    with tempfile.TemporaryDirectory(prefix="boot-prefix-build-") as name:
        root=Path(name);src=root/"src";lib=root/"lib";src.mkdir();lib.mkdir()
        env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(args.sdk)+":"+os.environ.get("PATH",""))
        base=FROZEN["recorded_original_modules"]
        graph={}
        def f(root,module,ext):
            return root/(module.replace(".","/")+ext)
        def compile(module):
            target=f(lib,module,".olean");target.parent.mkdir(parents=True,exist_ok=True)
            rel=f(Path(),module,".lean")
            deps=sp.check_output([lean,"--deps",rel],cwd=src,env=env,text=True).splitlines()
            for dep in graph[module]:
                assert str(f(lib,dep,".olean")) in deps,(module,dep,deps)
            sp.run([lean,"-DwarningAsError=true","-o",target,rel],cwd=src,env=env,check=True)
        for module,row in base.items():
            source=f(src,module,".lean");source.parent.mkdir(parents=True,exist_ok=True)
            if module.startswith("Cli."):
                data=(f(args.donor,module,".lean").read_bytes() if args.donor else
                      git_src(args.cli,PIN["Cli"],module.replace(".","/")+".lean"))
            else:
                data=git_src(REPO,PIN["source"],"lean/"+module.replace(".","/")+".lean")
            source.write_bytes(data)
            assert sha(source)==row["source"]
            if args.donor and module not in CHANGED:
                for ext in SUFFIXES:
                    orig=f(args.donor,module,ext);dest=f(lib,module,ext)
                    assert sha(orig)==row["facets"][ext];dest.parent.mkdir(parents=True,exist_ok=True)
                    # The lower inputs are immutable. Each changed module gets its own fresh file.
                    try: os.link(orig,dest)
                    except OSError: shutil.copyfile(orig,dest)
        (root/"version").write_bytes(git_src(REPO,PIN["source"],"version"))
        shutil.copyfile(HERE/"BootstrapPrefix.lean",f(src,CHANGED[0],".lean"))
        sp.run(["patch","--no-backup-if-mismatch","-p2","-i",str(HERE/"flags.patch")],cwd=src,check=True)
        modules=set(base)|set(CHANGED)
        for module in modules:
            source=f(src,module,".lean")
            names=re.findall(r"^(?:public\s+)?import\s+([\w.]+)",source.read_text(),re.M)
            graph[module]=[n for n in names if n in modules]
        for module,record in FROZEN["changes"].items():
            assert sha(f(src,module,".lean"))==record["source"]
        done=set(base)-set(CHANGED) if args.donor else set()
        while done!=modules:
            ready=sorted(n for n in modules-done if set(graph[n])<=done)
            assert ready,modules-done
            for n in ready:compile(n)
            done.update(ready)
        sp.run([args.sdk/"leanchecker","Patchelf.Main"],env=env,cwd=src,check=True)
        native=args.native
        if native is None:
            native=root/"native";archive=Path.home()/".cache/patchelf-research/verified-native"/NATIVE["native"]/"patchelf.zst"
            assert sha(archive)==NATIVE["compressed"]
            with native.open("wb") as fd:sp.run(["zstd","-dc",archive],stdout=fd,check=True)
            native.chmod(0o755)
        measured=json.loads(sp.check_output([sys.executable,HERE/"replay.py",lean,lib,native],text=True))
        assert measured==json.load(gzip.open(HERE/"results.json.gz"))
        print(f"{len(modules)}-module Main, kernel and {len(measured['cases'])} recorded cases reproduced.")


if __name__=="__main__":
    main()
