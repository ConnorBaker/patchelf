"""Replay the frozen publication baseline with the candidate's source pin."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
parser = argparse.ArgumentParser()
parser.add_argument("out", type=Path)
parser.add_argument("repo", type=Path, help="prebuilt trial production checkout")
parser.add_argument("lean", type=Path)
args = parser.parse_args()
out, repo, lean = args.out.resolve(), args.repo.resolve(), args.lean.resolve()
out.mkdir()
here = Path(__file__).resolve().parent
baseline = here.parent / "cache-publication-order"
source = (baseline / "run.py").read_text()
old = "136f2c8e461b22a8275034195a53af0cce08396a"
selected = "3b4421e555b2b22be9f52d69460d98858071be06"
if source.count(old) != 1:
    raise ValueError("unexpected baseline source")
(out / "run.py").write_text(source.replace(old, selected))
for item in ["Cases.lean", "receipt.json"]:
    shutil.copyfile(baseline / item, out / item)
exe = repo / "lean/.lake/build/bin/patchelf"
cases = out / "cases"
subprocess.run(["python3", out / "run.py", cases, exe, baseline / "../../loaded-version-world.tar.gz", lean, repo], check=True)
subprocess.run([exe,"--replace-needed","libchoice.so","other.so","--output","native-edited","ordinary"],cwd=cases,check=True)
# Use the prior named-section intervention on the REAL edited image.
native = (cases / "native-edited").read_bytes()
bad = bytearray(native)
sht, = struct.unpack_from("<I", bad, 32)
stride, count, names = struct.unpack_from("<HHH", bad, 46)
row = sht + stride * names
offset, size = struct.unpack_from("<II", bad, row + 16)
table = bad[offset:offset+size]
text = next(i for i in range(count) if table[struct.unpack_from("<I", bad, sht+stride*i)[0]:].split(b"\0",1)[0] == b".text")
marker = b".note.nixos.ldcache\0"
struct.pack_into("<II", bad, row + 16, len(bad), size+len(marker))
bad.extend(table + marker)
struct.pack_into("<I", bad, sht+stride*text, size)
(cases / "named-after").write_bytes(bad)
build = repo / "lean/.lake"
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[build/"build/lib/lean",build/"packages/Cli/.lake/build/lib/lean"])))
p = subprocess.run([lean, "-DwarningAsError=true","--run",here/"Retry.lean"],cwd=cases,env=env,capture_output=True,text=True)
if p.returncode: raise RuntimeError(p.stdout + p.stderr)
sparse=(cases/"sparse-result").read_bytes()
sha=lambda b: hashlib.sha256(b).hexdigest()
receipt={"product":selected,"native_binary":sha(exe.read_bytes()),"native_edited":sha(native),"sparse_edited":sha(sparse),"injected":sha(bad),"results":p.stdout.splitlines()}
(out/"retry.json").write_text(json.dumps(receipt,indent=2)+"\n")
if native != sparse: raise ValueError("independent native and sparse edits differ")
oracle=here/"retry.json"
if oracle.exists():
    expected=json.loads(oracle.read_text())
    for key in receipt.keys()-{"native_binary"}:
        if receipt[key]!=expected[key]:raise ValueError(key)
print(p.stdout,end="")
