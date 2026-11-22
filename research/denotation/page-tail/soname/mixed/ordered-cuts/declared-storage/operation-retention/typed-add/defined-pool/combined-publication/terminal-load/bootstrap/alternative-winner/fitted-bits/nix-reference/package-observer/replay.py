"""Compare Nix's recorded references for the same package tree and different declared inputs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ENV = os.environ | {"NIX_REMOTE": "daemon"}


def call(*command):
    return subprocess.check_output(command, env=ENV).strip().decode()


def replay(work):
    fixture = json.loads(gzip.decompress((HERE.parent / "verified.json.gz").read_bytes()))
    clean = fixture["registered"]["last31-mask8"]
    elf = Path(clean["output"])
    target, = fixture["registered"]["last31.so"]["references"]
    key = Path(target).name.partition("-")[0]
    assert len(key) == 32 and hashlib.sha256(elf.read_bytes()).hexdigest() == clean["sha256"]
    assert call("nix-store","--store","daemon","-q","--references",elf) == ""
    client = work / "client"
    subprocess.run(["cc","-Wall","-Werror",HERE.parent/"client.c","-ldl","-o",client],check=True)
    export = fixture["geometry"]["last31"]["export"]
    results = {}
    for shape in ["bare","name","symlink","split"]:
        twins = []
        for enrolled in [False,True]:
            opts = ["--store","daemon","--eval-store","daemon","--option","sandbox","false",
                    "--option","substitute","false",HERE/"package.nix","--argstr","elf",elf,
                    "--argstr","target",target,"--argstr","key",key,"--argstr","shape",shape,
                    "--arg","enrolled",str(enrolled).lower()]
            drv = call("nix-instantiate",*opts)
            eligible = call("nix-store","--store","daemon","-q","--requisites",drv).splitlines()
            assert (target in eligible) == enrolled
            out = Path(call("nix-build","--no-out-link",*opts))
            refs = call("nix-store","--store","daemon","-q","--references",out).splitlines()
            nar = subprocess.check_output(["nix-store","--store","daemon","--dump",out],env=ENV)
            assert out.joinpath("lib.so").read_bytes() == elf.read_bytes()
            assert (key.encode() in nar) == (shape in ("name","symlink"))
            assert refs == ([target] if enrolled and key.encode() in nar else [])
            copy = work / f"{shape}-{enrolled}"
            shutil.copytree(out,copy,symlinks=True)
            opened = call(client,copy/"lib.so",export,"456","8",key[1:])
            twins.append(nar)
            results[f"{shape}-{enrolled}"] = {
                "drv":drv,"package":str(out),"targetIsInput":enrolled,"references":refs,
                "hashInELF":key.encode() in elf.read_bytes(),"hashInNAR":key.encode() in nar,
                "narSHA256":hashlib.sha256(nar).hexdigest(),"elfSHA256":clean["sha256"],
                "relocatedClient":opened,
            }
        assert twins[0] == twins[1]
    return results


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verify",type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="elf-package-observer-") as t:
        rows=replay(Path(t))
    if args.verify:
        assert rows == json.loads(args.verify.read_text())
    else:
        print(json.dumps(rows,indent=2,sort_keys=True))
