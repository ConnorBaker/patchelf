"""Replay against a physically bound 42bf Main prefix and the matching SDK."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

packet = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("repository", type=Path)
parser.add_argument("baseline", type=Path)
parser.add_argument("sdk", type=Path)
parser.add_argument("--native", type=Path, help="optional 42bf native executable")
args = parser.parse_args()
repo, base, sdk = (p.resolve() for p in (args.repository, args.baseline, args.sdk))
before = "42bfde9a0ee214e415107ce7b4c00a8011b51130"
after = "43c0a6a1281e253227359e1b12b4da588d45c19e"
normal = "ad16a8530ac99abcb1904ddde496ad2719ddf1be:research/production-cli-parity/provider-name-retention/source-public/integrated-42bf/bindings.json.gz"
def git(spec):
    return subprocess.check_output(["git", "show", spec], cwd=repo)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix="foreign-soname-") as tmp:
    work = Path(tmp)
    new = work / "new"
    inputs = work / "inputs"
    inputs.mkdir()
    (work / "base").symlink_to(base, target_is_directory=True)
    (work / "version").write_bytes(git(before + ":version"))
    ledger = json.loads(gzip.decompress((packet / "bindings.json.gz").read_bytes()))
    parent = json.loads(gzip.decompress(git(normal)))
    changed = ["Patchelf.CLI.Flags", "Patchelf.Main"]
    for name, row in ledger.items():
        direct = Path(*name.split("."))
        for suffix in row["facets"]:
            relative = Path(str(direct) + suffix)
            source = base / relative
            target = new / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            assert digest(source) == parent[name]["facets"][suffix], source
            if name not in changed:
                target.symlink_to(source)
            elif suffix == ".lean":
                target.write_bytes(source.read_bytes())
    # The patch and final source digests permit replay without the optional archive ref.
    subprocess.run(["patch","-s","-p2","-i",str(packet/"product.patch")],cwd=new,check=True)
    env = {**os.environ, "LEAN_PATH": str(new), "SDK_BIN": str(sdk / "bin"),
           "PATH": str(sdk / "bin") + os.pathsep + os.environ["PATH"]}
    def run(argv, cwd=new):
        subprocess.run(argv, cwd=cwd, env=env, check=True)
    for name in changed:
        stem = name.replace(".", "/")
        run(["lean", "-DwarningAsError=true", "-o", stem+".olean", stem+".lean"])
        for suffix in ledger[name]["facets"]:
            assert digest(new/(stem+suffix)) == ledger[name]["facets"][suffix], (name,suffix)
    (new/"PrependLaw.lean").write_bytes((packet/"PrependLaw.lean").read_bytes())
    run(["lean","-DwarningAsError=true","-o","PrependLaw.olean","PrependLaw.lean"])
    run(["leanchecker","-v","PrependLaw"])
    for name in ["libbar","libfoo","source"]:
        spec = "471deccaf2e2c6344b50fc0fc80c771932776da5:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/"
        (inputs/name).write_bytes(gzip.decompress(git(spec+name+".gz")))
    (inputs/"ppc64").write_bytes(git("2b4b49d36b62690860414dd127f567be4f1f3208:tests/endianness/ppc64/libtest.so"))
    run(["lean","-c",work/"args.c","Patchelf/CLI/FlagArgs.lean"],cwd=base)
    code=(work/"args.c").read_text()
    boxed=re.search(r"(?ms)^LEAN_EXPORT lean_object\* l_Patchelf_CLI_readArgumentFile___boxed\([^;]*?\) \{.*?^\}\n\}",code)
    assert boxed
    (work/"wrapper.c").write_bytes(git(before+":lean/ffi/posix.c")+b"\n"+boxed[0].encode()+b"\n")
    run(["cc","-shared","-fPIC","-I"+str(sdk/"include"),work/"wrapper.c","-o",work/"posix.so"])
    command = [sys.executable,packet/"grid.py",work]
    run(command,cwd=repo)
    expected=json.loads(gzip.decompress((packet/"results.json.gz").read_bytes()))
    assert json.loads((work/"results.json").read_bytes())==expected
    if args.native:
        native = args.native.resolve()
        assert digest(native)=="26c28a9e1a51f67d73a6482b27a9abeb97f2213ec98e6c8b9d7e3dd3a957052e"
        env["ORACLE"]=str(native)
        run(command,cwd=repo)
        assert json.loads((work/"native.json").read_bytes())==expected
