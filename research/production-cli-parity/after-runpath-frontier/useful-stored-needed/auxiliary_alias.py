"""Test the boundary between the filename contract and a version auxiliary record."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for name in ("lean", "imports", "source", "out"):
    p.add_argument("--" + name, required=True, type=Path)
args = p.parse_args()
here = Path(__file__).resolve().parent
oracle = here.parent / "needed-substitution" / "replay.py"
nodes = [n for n in ast.parse(oracle.read_text()).body if isinstance(n, ast.FunctionDef) and n.name in ("u16","u64","inspect")]
ns = {"struct": struct}
exec(compile(ast.Module(nodes, []), str(oracle), "exec"), ns)
inspect = ns["inspect"]
source = args.source.read_bytes()
_, _, sections, _ = inspect(source)
table, = [s for s in sections if s[1] == 0x6ffffffe]
data = bytearray(source)
# Point the first auxiliary record into its own header. Its hash now shares vn_file.
struct.pack_into("<I", data, table[4]+8, 4)
old = inspect(data)[0]
args.out.mkdir(parents=True, exist_ok=True)
work = Path(tempfile.mkdtemp(prefix="auxiliary alias ", dir=args.out.resolve()))
input_file, output_file = work/"input.elf", work/"output.elf"
input_file.write_bytes(data)
env = {k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
env["LEAN_PATH"] = str(args.imports.resolve())
request = ["libalpha.so","alpha.so"]
subprocess.run([args.lean.resolve(),"--run",here/"NeededUsefulMain.lean","set",input_file,output_file,*request],env=env,check=True)
out = output_file.read_bytes()
new = inspect(out)[0]
for side in ("runtime", "section"):
    a, b = old[side][0], new[side][0]
    assert [a["filename"], b["filename"]] == request
    assert a["aux"][0][1] == a["index"] and b["aux"][0][1] == b["index"] and a["index"] != b["index"]
digest = lambda data: hashlib.sha256(data).hexdigest()
assert input_file.read_bytes() == data
report = dict(source_sha256=digest(source),alias_input_sha256=digest(data),output_sha256=digest(out),
              request=request,source=old["runtime"][0],emitted=new["runtime"][0],executed_natively=False)
(work/"auxiliary-alias.json").write_text(json.dumps(report,indent=2)+"\n")
print(work/"auxiliary-alias.json")
