"""Compare the actual main process interpretation and original-source proof on a verified warm baseline."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
arg = argparse.ArgumentParser(description=__doc__)
for name in ("repo", "baseline", "sdk", "cpp"):
    arg.add_argument("--" + name, type=Path, required=True)
opt = arg.parse_args()
sdk, baseline = opt.sdk.resolve(), opt.baseline.resolve()
load = lambda f: json.loads(gzip.decompress(f.read_bytes()))
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
old, new = load(here.parent / "original-ledger.gz"), load(here / "bindings.json.gz")
cases = load(here / "cases.json.gz")
source = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz"
blob = subprocess.check_output(["git", "-C", opt.repo, "show", "7cbfc816fe:" + source])
with tarfile.open(fileobj=io.BytesIO(blob)) as kit:
    original = kit.extractfile("one").read()
assert sha(opt.cpp) == "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
assert "4.29.1" in subprocess.check_output([sdk/"lean", "--version"], text=True)
changed = ["Patchelf.CLI.Flags", "Patchelf.Main", "ShippingPublic", "PublicAction", "ChangedCommand"]
def measure(file):
    b = file.read_bytes()
    return [sha(file), file.stat().st_mode & 511, b.count(b"/nix/store/0123456789abcdfghijklmnpqrsvwxyz-oldlib"),
            b.count(b"0123456789abcdfghijklmnpqrsvwxyz")]
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp).resolve()
    tier = work/"new"
    tier.mkdir()
    (work/"version").write_bytes(subprocess.check_output(["git","-C",opt.repo,"show","4f4160d1:version"]))
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"], LEAN_PATH=str(tier))
    for name, row in old.items():
        f = Path(*name.split("."))
        assert all(old[dep]["artifact"] == sig for dep,sig in row["deps"].items())
        assert sha(baseline/f.with_suffix(".lean")) == row["source"]
        assert sha(baseline/f.with_suffix(".olean")) == row["artifact"]
        if name not in new: continue
        (tier/f).parent.mkdir(parents=True, exist_ok=True)
        for ext in [".lean"] + ([] if name in changed else [".olean", ".ir", ".olean.server", ".olean.private"]):
            file = f.with_suffix(ext)
            if (baseline/file).is_file():
                if name in changed: shutil.copyfile(baseline/file, tier/file)
                else: (tier/file).symlink_to(baseline/file)
    subprocess.run(["patch","-s","-p1","-i",here/"branch.patch"],cwd=tier,check=True)
    for name in changed:
        f = Path(*name.split("."))
        subprocess.run([sdk/"lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f.with_suffix(".lean")],
                       cwd=tier,env=env,check=True)
        deps = subprocess.check_output([sdk/"lean","--deps",f.with_suffix(".lean")],cwd=tier,env=env,text=True)
        actual = {".".join(Path(line).relative_to(tier).with_suffix("").parts)
                  for line in deps.splitlines() if Path(line).is_relative_to(tier)}
        assert actual == set(new[name]["deps"]), name
    for name, row in new.items():
        f = Path(*name.split("."))
        assert all(new[dep]["artifact"] == sig for dep,sig in row["deps"].items())
        assert sha(tier/f.with_suffix(".lean")) == row["source"] and sha(tier/f.with_suffix(".olean")) == row["artifact"]
    subprocess.run([sdk/"leanchecker","ChangedCommand"],cwd=tier,env=env,check=True)
    folder = work/"cases"
    folder.mkdir()
    for name,row in cases["source"].items():
        data=bytearray(original)
        for i,b in row["changes"]:
            raw=bytes.fromhex(b)
            data[i:i+len(raw)] = raw
        (folder/name).write_bytes(data)
        assert sha(folder/name) == row["sha"]
    for key,prefix in [("old",baseline),("new",tier)]:
        env["LEAN_PATH"] = str(prefix)
        for group in ["outputs","more","store"]:
            rows=[r for r in cases["runs"] if r["group"]==group]
            outputs = work/(group+"-"+key)
            outputs.mkdir()
            args=[]
            for r in rows:
                dst=outputs/r["label"];dst.write_bytes(b"SENTINEL");dst.chmod(0o640)
                args.append("|".join([r["label"],str(folder/r["source"]),str(dst),*r["args"]]))
            inputs=outputs/"inputs";inputs.write_text("\n".join(args))
            proc=subprocess.run([sdk/"lean",here/"Cases.lean"],cwd=work,env=dict(env,CASES=str(inputs)),
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True)
            lines={n:[int(code),body] for n,body,code in re.findall(r"^(\S+) BEGIN\n(.*?)^\1 RC (\d+)$",
                        proc.stdout.replace(str(work),"<work>"),re.M|re.S)}
            for r in rows: assert lines[r["label"]]+measure(outputs/r["label"])==r[key],(key,r["label"])
        env["CASES"]=",".join(line.split(":")[0] for line in (here/(key+"-qualify.log")).read_text().splitlines())
        test=work/"Qualify.lean"
        body=(here.parent/"OriginalCases.lean").read_text().replace("dispatch and publication derived","admitted")
        test.write_text(body if key=="old" else body.replace("import OriginalCommand","import ChangedCommand"))
        assert subprocess.check_output([sdk/"lean",test],cwd=work,env=env,text=True)==(here/(key+"-qualify.log")).read_text()
    for r in cases["runs"]:
        if "upstream" not in r: continue
        dst=work/"reference";dst.write_bytes(b"SENTINEL");dst.chmod(0o640)
        subprocess.run([opt.cpp,*r["args"],"--output",dst,folder/r["source"]],check=True)
        assert measure(dst)==r["upstream"],r["label"]
print("197 bound modules; both source qualifiers; 106 ordinary commands per Lean route and 24 upstream comparisons passed")
