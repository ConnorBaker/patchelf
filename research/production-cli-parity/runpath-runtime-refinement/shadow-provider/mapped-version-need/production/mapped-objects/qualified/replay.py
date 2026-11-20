"""Recheck the new object projection on a verified dabd3157 build and 136f2c8e executable."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ("parent", "product", "sdk", "objects", "swaps", "editor", "qemu", "sysroot", "out"):
    parser.add_argument("--" + key, required=True, type=Path)
args = parser.parse_args()
args = argparse.Namespace(**{k: v.resolve() for k, v in vars(args).items()})
here = Path(__file__).resolve().parent
rec = json.loads((here / "results.json").read_text())
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
if sha(args.editor) != rec["binary"]:
    raise ValueError("different production executable")
if subprocess.check_output(["git", "-C", args.product, "rev-parse", "HEAD:lean"], text=True).strip() != "18775413dd27d6cbd7b61105ac24f62d44ae6fca":
    raise ValueError("different production Lean tree")
for name, digest in {
    "absent": "e073eb4331e67b44620ce3c4d80c2e4fbcb113afcdc2b940f6aa130bca49dddb",
    "count-one": "341663d11f49f6d04c666c654cbe01345e6b7cdcf3ffdda4724baca569bd26a9",
}.items():
    if sha(args.swaps / name) != digest:
        parser.error(f"--swaps/{name} must be the two-name input.elf from the parent replay (SHA-256 {digest})")
args.out.mkdir(exist_ok=False)
build = args.out / "build"
build.mkdir()
for source in args.parent.iterdir():
    (build / source.name).symlink_to(source)
cli = args.product / "lean/.lake/packages/Cli/.lake/build/lib/lean"
env = dict(HOME=os.environ["HOME"], PATH=os.environ["PATH"], LEAN_PATH=os.pathsep.join(map(str, [build, cli])))
lean = [str(args.sdk / "lean"), "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
def compile_file(name):
    src = build / (name + ".lean")
    out = build / (name + ".olean")
    out.unlink(missing_ok=True)
    subprocess.run(lean + ["-o", str(out), str(src)], cwd=build, env=env, check=True)
def copy(name, file):
    dest = build / (name + ".lean")
    dest.unlink(missing_ok=True)
    shutil.copyfile(file, dest)
for name, expected in rec["sourceProofs"].items():
    src = here / (name + ".lean")
    copy(name, src if src.exists() else args.parent / (name + ".lean"))
    if name == "ProjectFile":
        subprocess.run(["patch", "--quiet", "-p0", "-i", str(here / "ProjectFile.patch")], cwd=build, check=True)
    if sha(build / (name + ".lean")) != expected["source"]:
        raise ValueError("source mismatch for " + name)
    compile_file(name)
for n in ("ObjectCase", "CompareCoordinates", "SwapCase"):
    copy(n, here / (n + ".lean"))
    compile_file(n)
files = [args.objects / (k + "-" + v) for k in ("same","shadow") for v in ("object","provider")]
def run_case(name, fs):
    ret = subprocess.check_output(lean + ["--run", str(build / (name + ".lean")), *map(str,fs)],cwd=build,env=env,text=True)
    (args.out / (name + ".txt")).write_text(ret)
    return ret
one = run_case("ObjectCase",files)
for label in ("covered=true", "roots=true", "tables=true", "projected=true","public=spell true","reopened=true","allMeanings=true"):
    if one.count(label) != 4:
        raise ValueError("single replacement discrepancy: " + label)
coords = args.out / "coordinates"
subprocess.run(["python3",here/"coordinates.py",files[2],coords],check=True)
two = run_case("CompareCoordinates",[files[2],coords/"equal",coords/"different"])
if "equal=true" not in two or "equal=false" not in two:
    raise ValueError("coordinate test")
def guest(file,providers):
    return subprocess.run([args.qemu, "-L", args.sysroot, "-U", "LD_PRELOAD", "-E",
        "LD_LIBRARY_PATH="+str(providers),file],stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30).returncode
assert [guest(f,args.objects/"a") for f in (files[2],coords/"equal",coords/"different")] == [8,8,9]
swap_dir=args.out/"swaps"
subprocess.run(["python3",here/"swap-objects.py",args.swaps,swap_dir],check=True)
fixtures=sorted(swap_dir.iterdir())
driver=build/"CheckSwaps.lean"
driver.write_text("import SwapCase\n#eval inspectSwap "+json.dumps([str(f) for f in fixtures])+"\n")
actual=subprocess.check_output(lean+[str(driver)],cwd=build,env=env,text=True)
(args.out/"swap.txt").write_text(actual)
for f in fixtures:
    orig = rec["swapNative"][f.name]
    line = next(line for line in rec["swapCertificates"] if line.startswith(f.name+":"))
    if sha(f)!=orig["original"] or line not in actual:
        raise ValueError("changed fixture or qualification: " + f.name)
    f.chmod(0o755)
    dst=args.out/(f.name+".elf")
    dst.write_bytes(b"refused")
    dst.chmod(0o755)
    result=subprocess.run([args.editor,"--replace-needed","libchoice.so","other.so","--replace-needed",
        "other.so","libchoice.so","--output",dst,f],capture_output=True,timeout=30)
    if result.returncode != orig["status"] or sha(dst)!=orig["target"] or guest(f,args.swaps/"a")!=orig["sourceGuest"]:
        raise ValueError("unexpected public result: "+f.name)
    if result.returncode==0 and guest(dst,args.swaps/"a")!=orig["targetGuest"]:
        raise ValueError("unexpected emitted guest result: "+f.name)
print("Matched certificates, observations and native results.")
