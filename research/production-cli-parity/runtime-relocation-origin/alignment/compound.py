"""Build a DSO and compare a compound path/rename edit with its separate stages."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

binary, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
work.mkdir(exist_ok=False)
os.chdir(work)
Path("exports.c").write_text("""int north(void){return 37;}
int south(void){return 91;}
int from_north(void){return north();}
extern __typeof(north) alias_north __attribute__((alias("north")));
""")
Path("rename.map").write_text("north south\nsouth other\nalias_north alias_new\n")
subprocess.run([os.environ.get("CC", "cc"), "-fPIC", "-shared", "-Wl,--hash-style=gnu",
                "-Wl,-rpath,/old", "exports.c", "-o", "source.so"], check=True)
def digest(file):
    return hashlib.sha256(Path(file).read_bytes()).hexdigest()
before = digest("source.so")
path = ["--set-rpath", "/substantially/longer/than/original"]
rename = ["--rename-dynamic-symbols", "rename.map"]
for file, options, dest in [("source.so", path, "middle.so"),
                            ("middle.so", rename, "sequential.so"),
                            ("source.so", path + rename, "compound.so")]:
    subprocess.run([binary, *options, "--output", dest, file], check=True)
def observe(file):
    rows = subprocess.check_output(["readelf", "-rW", file], text=True)
    match = re.search(r"[0-9a-f]+\s+([0-9a-f]+)\s+R_AARCH64_JUMP_SLOT\s+[0-9a-f]+\s+(north|south) \+ 0", rows)
    if not match:
        raise ValueError("native AArch64 JUMP_SLOT referring to provider expected")
    result = subprocess.check_output([sys.executable, "-c", "import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).from_north())", str(work / file)])
    return dict(name=match[2], sym=int(match[1], 16) >> 32, native=int(result), sha256=digest(file))
obs = {f: observe(f + ".so") for f in ("source","middle","sequential","compound")}
assert obs["source"]["sha256"] == before
assert all(o["native"] == 37 for o in obs.values())
assert obs["source"]["name"] == obs["middle"]["name"] == "north"
assert obs["source"]["sym"] == obs["middle"]["sym"]
assert obs["compound"] == obs["sequential"]
assert obs["compound"]["name"] == "south" and obs["compound"]["sym"] != obs["source"]["sym"]
print(json.dumps(dict(binary=digest(binary), readings=obs), indent=2))
