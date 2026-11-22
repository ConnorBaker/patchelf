"""Rebuild both native entries for the selective package-reader experiment."""
import argparse
from collections import Counter
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = Path(subprocess.check_output(["git","-C",HERE,"rev-parse","--show-toplevel"],text=True).strip())
BASE = "87ba100f819600d"
TESTS = "7a53c74723f3b0125bf7fb044e95654a0b43e1d4"
SELECT = runpy.run_path(str(HERE/"selective-roster/replay.py"))
BOUNDARY = runpy.run_path(str(HERE/"roster-boundary.py"))
from native import fixtures, digest, loader


def build(work, sdk, product, shared, combined):
    base = work/"original"
    data = subprocess.check_output(["git","-C",REPO,"archive",BASE,"lean","version"])
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        tar.extractall(base,filter="data")
    source = base/"lean"
    for name in SELECT["base"]["PRODUCT"]:
        f = SELECT["G"]["path"](name)
        data = (product/f).read_bytes()
        assert digest(data) == SELECT["GRAPH"][name]["source"], name
        if name.startswith("Patchelf."):
            (source/f).write_bytes(data)
    if shared:
        packet = HERE/"shared-object-reader"
        subprocess.run(["patch","-s","-p1","-i",packet/"product.patch"],cwd=source,check=True)
        delta = json.loads(gzip.decompress((packet/"bindings-delta.json.gz").read_bytes()))
        for name in SELECT["base"]["PRODUCT"]:
            if name.startswith("Patchelf."):
                f = SELECT["G"]["path"](name)
                expected = delta.get(name,SELECT["GRAPH"][name])["source"]
                assert digest((source/f).read_bytes()) == expected, name
    if combined:
        for patch in (HERE/"shared-object-reader/print-set/product.patch",HERE/"shared-object-reader/print-set/owned-tail/product.patch"):
            subprocess.run(["patch","-s","-p1","-i",patch],cwd=base,check=True)
        expected = {"Patchelf/CLI/Flags.lean":"5f3b51ab6c6f91e5a3ea84a82fcecd34ac9273aabcfda45ca5337b7596be0eb2",
                    "Patchelf/Elf/FileTrailer.lean":"b954faac634e46e156d6cf9b55bec37980ec138ef2eabd250d065dad6c66fa08"}
        assert all(digest((source/f).read_bytes())==h for f,h in expected.items())
    cli = source/".lake/packages/Cli"
    cli.parent.mkdir(parents=True)
    subprocess.run(["git","clone","-q","--no-hardlinks",REPO/"lean/.lake/packages/Cli",cli],check=True)
    assert subprocess.check_output(["git","-C",cli,"rev-parse","HEAD"],text=True).strip()=="7802da01beb530bf051ab657443f9cd9bc3e1a29"
    for n in SELECT["base"]["PRODUCT"]:
        if n.startswith("Cli."):
            assert digest((cli/SELECT["G"]["path"](n)).read_bytes()) == SELECT["GRAPH"][n]["source"]
    subprocess.run(["git","-C",cli,"remote","set-url","origin","https://github.com/leanprover/lean4-cli.git"],check=True)
    shutil.copyfile(HERE.parent/"FileRun.lean",source/"FileRun.lean")
    with (source/"lakefile.lean").open("a") as f:
        f.write("\nlean_exe enrolled where\n  root := `FileRun\n")
    env = {k:v for k,v in os.environ.items() if k not in ("LEAN_PATH","LEAN_SRC_PATH")}
    env["PATH"] = str(sdk)+os.pathsep+env["PATH"]
    with (work/"build.log").open("w") as log:
        run = subprocess.run([sdk/"lake","build","patchelf","enrolled"],cwd=source,env=env,stdout=log,stderr=subprocess.STDOUT)
    if run.returncode:
        raise RuntimeError((work/"build.log").read_text()[-3000:])
    return [source/".lake/build/bin"/f for f in ("patchelf","enrolled")]


def cases(work, shell, enrolled):
    root=work/"package"
    root.mkdir()
    fixtures(REPO,root)
    cache=root/"cache"
    subprocess.run([shell,"--build-resolution-cache","--output",cache,root/"watch"],check=True)
    ancestor=BOUNDARY["COMMON"]
    data=BOUNDARY["high_owner"](cache)
    for label,raw in [("late",data),("early",ancestor["permute"](data))]:
        src, dst=root/"input",root/"output"
        src.write_bytes(raw)
        loader(src)
        for mode,cmd,byte in [("ordinary",[shell],224),("enrolled",[enrolled,"25:50","--"],200)]:
            dst.write_bytes(b"untouched")
            subprocess.run([*cmd,*BOUNDARY["CTL"]["REPLACE"],"--output",dst,src],capture_output=True,check=True)
            assert src.read_bytes()==raw and BOUNDARY["read50"](dst.read_bytes())==byte
            assert b".note.nixos.ldcache" not in ancestor["sections"](dst.read_bytes())[2]
            subprocess.run([shell,"validate",dst],check=True,capture_output=True)
            loader(dst)
            print(label,mode,digest(raw),digest(dst.read_bytes()),byte,flush=True)


def named(work, editor, receipt):
    older=next(REPO.glob("research/**/normal-native-b606a959d/paired.py"))
    ctx=runpy.run_path(str(older))
    # This historical harness locates two fixture directories by absolute path.
    # Only run when both are free and only remove directories created by named().
    for path in (ctx["kit"].FIXTURES,ctx["kit"].ZSH):
        if path.exists():
            raise RuntimeError(f"suite fixture directory already in use: {path}")
    bind=ctx["named"].__globals__
    output=work/"out"
    stage=work/"kit"
    output.mkdir()
    stage.mkdir()
    (work/"rev").write_text(TESTS)
    bind.update(d=work,o=output,stage=stage,ed=editor)
    bind["named"]()
    suite=json.loads(gzip.decompress((output/"suite.json.gz").read_bytes()))
    if receipt:
        receipt.write_bytes((output/"suite.json.gz").read_bytes())
    print("official",dict(Counter(suite["official"].values())),"local",dict(Counter(suite["local"].values())),
          "property",suite["property"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path)
    p.add_argument("flat_product",type=Path)
    p.add_argument("--suite-receipt",type=Path)
    p.add_argument("--shared",action="store_true",help="use the shared scalar and package object readers")
    p.add_argument("--combined",action="store_true",help="include the shared reader and the two package CLI corrections")
    args=p.parse_args()
    with TemporaryDirectory(prefix="patchelf-native-package-review-") as tmp:
        work=Path(tmp)
        shell,enrolled=build(work,args.sdk.resolve(),args.flat_product.resolve(),args.shared or args.combined,args.combined)
        for f in (shell,enrolled):
            with f.open("rb") as stream:
                print(f.name,hashlib.file_digest(stream,"sha256").hexdigest(),flush=True)
        cases(work,shell,enrolled)
        if args.suite_receipt:
            named(work,shell,args.suite_receipt)
        if args.combined:
            checkout=work/"original"
            subprocess.run(["patch","-s","-p1","-i",HERE/"shared-object-reader/print-set/test.patch"],cwd=checkout,check=True)
            env=dict(os.environ,PATCHELF_BIN=str(shell))
            subprocess.run(["sh",checkout/"lean/tests/cases/61-cli-program-roles.sh"],cwd=checkout,env=env,check=True)
            print("complete-file print and SET comparison passed",flush=True)
