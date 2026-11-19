"""Build the pinned native AArch64 proposal privately; no installation step."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--work", required=True, type=Path)
parser.add_argument("--jobs", type=int, default=8)
args = parser.parse_args()
if platform.machine() != "aarch64":
    raise SystemExit("This reconstruction records the native Linux AArch64 patch set.")
if args.jobs < 1:
    raise SystemExit("--jobs must be positive.")
here = Path(__file__).resolve().parent
pins = json.loads((here/"build-inputs.json").read_text())
work = Path(tempfile.mkdtemp(prefix="native-glibc-", dir=args.work)).resolve()
reference = work/"inputs"
reference.mkdir()
steps = []

def fetch(item):
    dest = reference/item["file"]
    subprocess.run(["curl","-fLsS","--retry","2",item["url"],"-o",str(dest)],check=True)
    if hashlib.sha256(dest.read_bytes()).hexdigest() != item["sha256"]:
        raise SystemExit(f"Hash mismatch for {dest.name}")
    return dest

def step(name, args, cwd):
    command = list(map(str,args))
    with (work/(name+".log")).open("wb") as log:
        result = subprocess.run(command,cwd=cwd,env={**os.environ,"LC_ALL":"C"},
                                stdout=log,stderr=subprocess.STDOUT)
    steps.append(dict(command=command,cwd=str(cwd),exit=result.returncode))
    (work/"build-steps.json").write_text(json.dumps(steps,indent=2)+"\n")
    result.check_returncode()

with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(fetch,[pins["tarball"],pins["recipe"],*pins["patches"]]))
step("extract",["tar","xf",reference/pins["tarball"]["file"]],work)
source=work/"glibc-2.42"
for i, patch in enumerate(pins["patches"]):
    step(f"patch-{i}",["patch","--forward","--batch","-p1","-i",reference/patch["file"]],source)
build=work/"build"
build.mkdir()
step("configure",[source/"configure","--prefix="+str(work/"unused-prefix"),"--disable-werror",
                  "--disable-profile","--without-selinux"],build)
step("make",["make",f"-j{args.jobs}"],build)
print(build/"elf/ld.so")
print(build)
