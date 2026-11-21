"""Replay on the verified Lean 4.29.1 ordinary Main tier and the GNU i386 guest kit."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

p = argparse.ArgumentParser()
for name in ("repo", "sdk", "tier", "qemu", "loader"):
    p.add_argument("--" + name, required=True, type=Path)
args = p.parse_args()
repo, sdk, tier, qemu, loader = (x.resolve() for x in vars(args).values())
here = Path(__file__).resolve().parent
area = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/"
def blob(pin, path):
    return subprocess.check_output(["git", "-C", repo, "show", pin + ":" + path])

def digest(data):
    return hashlib.sha256(data).hexdigest()

ledger = json.loads(gzip.decompress(blob("11818edcc76855af4f7f72be2ea5397d572b8d7f",
    "research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/bindings.json.gz")))
seen = set()
def verify(mod):
    if mod in seen:
        return
    seen.add(mod)
    row = ledger[mod]
    path = tier / mod.replace(".", "/")
    for ext, key in {".lean":row["source"], ".olean":row["artifact"], **row["facets"]}.items():
        assert digest(Path(str(path) + ext).read_bytes()) == key, (mod, ext)
    for dep, key in row["direct"].items():
        assert ledger[dep]["artifact"] == key
        verify(dep)
verify("Patchelf.Main")
assert len(seen) == 142
old = "7cbfc816fe0e4441d53f39149a01c780f62cddaf"
with tempfile.TemporaryDirectory(prefix="set-and-rename-") as tmp:
    d = Path(tmp)
    (d/"pkg").mkdir()
    with tarfile.open(fileobj=io.BytesIO(blob(old, area+"independent/versym-inputs.tar.gz"))) as kit:
        for n in ("one", "both.so", "old.so"):
            (d/"pkg"/n).write_bytes(kit.extractfile(n).read())
    proof = blob(old, area+"action/object-projection/FactorAction.lean").replace(
        b"simp [Source.meaning,applyRename", b"simp [Source.meaning,rolesMeaning,applyRename")
    assert digest(proof) == "40dffc63b6c472de422c469d1400fdac7a34d024f397b6934cd743ed5eef23ef"
    (d/"FactorAction.lean").write_bytes(proof)
    (d/"Normal.lean").write_text("import Patchelf.Main\n")
    shutil.copy(here/"Compare.lean",d)
    env = {**os.environ, "LEAN_PATH":f"{d}:{tier}", "PATH":str(sdk/"bin")+":"+os.environ["PATH"]}
    def lean(*cmd):
        return subprocess.check_output([sdk/"bin"/"lean", *cmd],cwd=d,env=env)
    log = lean("-DwarningAsError=true","-o","FactorAction.olean","FactorAction.lean")
    assert b"sorryAx" not in log
    subprocess.run([sdk/"bin"/"leanchecker","FactorAction"],cwd=d,env=env,check=True)
    for mode, sha in enumerate(("6adf682c92db143f01fd842267934de4ffacf804ac0cbacf13a93cf4559d8e46",
                                "05f63456a42f3d8c86926773b50c0469f0bb7d91ca418c57b3b5c38d1dfe7aa8")):
        out = d/f"out-one-{mode}"
        out.write_bytes(b"sentinel")
        lean("--run","Normal.lean",*(["--force-rpath"] if mode else []),"--output",str(out),
             "--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so","VER_2",str(d/"pkg/one"))
        assert digest(out.read_bytes()) == sha
    assert lean("-DwarningAsError=true","-o","Compare.olean","Compare.lean") == (here/"values.log").read_bytes()
    (d/"run/guest/lib").mkdir(parents=True)
    (d/"run/a").mkdir()
    shutil.copy(loader,d/"run/guest/lib/ld-linux.so.2")
    shutil.copy(d/"pkg/old.so", d/"run/a/libchoice.so")
    expected = json.loads((here/"guest.json").read_text())
    for fixture in ("both.so","old.so",None):
        current = d/"run/a/VER_2"
        if fixture:
            shutil.copy(d/"pkg"/fixture,current)
        else:
            current.unlink()
        for exe in ("pkg/one","out-one-0","out-one-1"):
            shutil.copy(d/exe,d/"run/app")
            (d/"run/app").chmod(0o755)
            res = subprocess.run([qemu,"-L","guest","-E","LD_DEBUG=bindings","./app"],cwd=d/"run",
                                  env={"LC_ALL":"C","PATH":os.environ["PATH"]},capture_output=True,text=True)
            lines = res.stderr.replace(str(d/"run"),"GUEST").splitlines()
            actual = {"status":res.returncode,"binding":[s.split(":",1)[-1].strip() for s in lines if "normal symbol `choice'" in s],
                      "error":[s for s in lines if "cannot open" in s or "not found" in s][-1:]}
            assert actual == expected[f"{fixture}:{exe}"], actual
print("PASS: 142 bound modules, replacement law, two normal SET + replacement commands, nine guest runs")
