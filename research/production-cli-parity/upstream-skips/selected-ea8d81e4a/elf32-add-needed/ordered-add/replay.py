"""Admit original ADD inputs, check the actual normal Main, and retire the shared-prefix overlay."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("product", type=Path, help="complete audited ecbf direct-VM prefix")
parser.add_argument("sdk", type=Path, help="Lean 4.29.1 bin")
parser.add_argument("--compact", action="store_true")
args = parser.parse_args()
product = args.product.resolve()
sdk = args.sdk.resolve()
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
revision = "f62c50322ac7f861544864630f863c60e7915aca" if args.compact else "8e197a049a70ab8e78e6a5f68a997d8a54881fce"
expected = json.loads(gzip.decompress((here / ("compact.gz" if args.compact else "selected.gz")).read_bytes()))
changed = ["Patchelf.Elf.OrderedAdd", "Patchelf.CLI.Flags", "Patchelf.Main"]
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def gitfile(pin, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{pin}:{path}"])
with tempfile.TemporaryDirectory(prefix="add-needed-source-") as tmp:
    w = Path(tmp)
    tier = w / "lean"
    tier.mkdir()
    (w / "version").write_bytes(gitfile(revision, "version"))
    env = dict(os.environ, LEAN_PATH=str(tier), PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    for name, row in expected.items():
        rel = Path(*name.split("."))
        source = tier / rel.with_suffix(".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        if name in changed:
            source.write_bytes(gitfile(revision, "lean/"+str(rel.with_suffix(".lean"))))
        else:
            for ext, digest in {".lean": row["source"], **row["facets"]}.items():
                f = product / (str(rel)+ext)
                assert sha(f)==digest, (name, ext)
                (tier / (str(rel)+ext)).symlink_to(f.resolve(strict=True))
        assert sha(source)==row["source"], name
        for dep, digest in row["direct"].items():
            assert digest==expected[dep]["facets"][".olean"]
    for name in changed:
        rel = Path(*name.split("."))
        run = lambda cmd: subprocess.run(cmd, cwd=tier, env=env, check=True)
        links = subprocess.check_output([sdk/"lean", "--deps", rel.with_suffix(".lean")], cwd=tier, env=env, text=True).splitlines()
        got = {'.'.join(Path(line).relative_to(tier).with_suffix('').parts) for line in links if Path(line).is_relative_to(tier)}
        assert got==set(expected[name]["direct"]), (name, got, expected[name]["direct"])
        run([sdk/"lean", "-DwarningAsError=true", "-o", rel.with_suffix(".olean"), rel.with_suffix(".lean")])
        run([sdk/"leanchecker", name])
    with tarfile.open(here.parent/"fixtures.tar.gz") as tar:
        for name in ["ordinary", "large", "libfoo.so", "libbar.so"]:
            path = w/"inputs"/name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(tar.extractfile("lld/"+name).read())
            assert sha(path)==json.loads((here.parent/"manifest.json").read_text())["lld/"+name]["sha256"]
    for py in ["place.py", "compact.py", "controls.py", "watch_nobits.py", "bounds.py"]:
        shutil.copyfile(here/py,w/py)
        subprocess.run(["python3",w/py],cwd=w,check=True)
    for src, expected_log in [("Case.lean","compact-normal.log" if args.compact else "checked-normal.log"),
                              ("CheckedCases.lean","compact-cases.log" if args.compact else "checked-cases.log"),
                              *(([("Boundary.lean","boundary.log")] if args.compact else []))]:
        result = subprocess.run([sdk/"lean",here/src],cwd=w,env=env,check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        assert result.stdout == (here/expected_log).read_text(), (src,result.stdout)
    suffix = ".compact" if args.compact else ".placed"
    for name in ["ordinary","large"]:
        assert (w/(name+".normal")).read_bytes()==(w/(name+suffix)).read_bytes()
print(revision,"complete Main, certified producer, controls and expected whole bytes passed")
