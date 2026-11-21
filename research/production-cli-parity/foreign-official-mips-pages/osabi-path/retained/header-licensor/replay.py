"""Compare the two research header admissions against a previously built grouped 391 proof graph."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
p.add_argument("lean", type=Path)
p.add_argument("group", type=Path, help="path to the bound GroupSource.lean")
p.add_argument("imports", help="colon-separated paths to its existing 391 proof and production roots")
p.add_argument("--timing", action="store_true")
a = p.parse_args()
lean, group = a.lean.resolve(), a.group.resolve()
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(group.read_bytes()) == "8fe344fc2235099808d200dd9c0faf49d2a8c5aa0baa6dadaadacb5fca2c19cc"
imports = [Path(s).resolve() for s in a.imports.split(":")]
for mod,digest in json.loads((here/"facets.json").read_text()).items():
    assert sha(next(d/mod for d in imports if (d/mod).is_file()).read_bytes()) == digest, mod

with tempfile.TemporaryDirectory() as name:
    t = Path(name)
    env = dict(os.environ, LEAN_PATH=":".join(map(str,[t,*imports])), HEADER_INPUTS=name,
               PATH=str(lean.parent)+os.pathsep+os.environ["PATH"])
    def run(args):
        return subprocess.check_output(args,cwd=t,env=env,text=True,stderr=subprocess.STDOUT)
    for f in here.glob("*.lean"):
        shutil.copyfile(f,t/f.name)
    src = group.read_text()
    initial = "  let h ← resource src code\n  let ⟨head⟩ ← permitted h\n"
    assert src.count(initial) == 1
    replaced = src.replace(initial,"  let ⟨h,head⟩ ← SinglePermit.resource src code\n")
    (t/"Matched.lean").write_text(replaced.replace("import HeaderPermit","import SinglePermit"))
    body = replaced.split("def source (src text",1)[1].split("end OsAbiCheck",1)[0]
    (t/"Joined.lean").write_text("import SinglePermit\nimport GroupSource\nopen Patchelf Elf ClassView StoredNeeded CLI\nnamespace OsAbiCheck\nset_option maxHeartbeats 1000000\nattribute [local irreducible] Format.field\ndef joined (src text"+body+"end OsAbiCheck\n#print axioms OsAbiCheck.joined\n")
    for m in ("SinglePermit","Compact","Inclusion","Matched","Joined"):
        print(run([lean,"-DwarningAsError=true","-o",f"{m}.olean",f"{m}.lean"]),end="")
        run([lean.with_name("leanchecker"),m])
    base = gzip.decompress((here.parents[2]/"mode-only/native-799efe3a/fixtures/free.elf.gz").read_bytes())
    (t/"original").write_bytes(base)
    for label in ("section","pht","sht"):
        raw = bytearray(base)
        if label == "section":
            pos = struct.unpack_from("<I",raw,32)[0]+36*40
            assert struct.unpack_from("<I",raw,pos+4)[0] == 1
            assert struct.unpack_from("<I",raw,pos+20)[0] == 0
            struct.pack_into("<II",raw,pos+16,7,1)
        elif label == "pht":
            struct.pack_into("<I",raw,28,4)
        else:
            struct.pack_into("<I",raw,32,7)
            struct.pack_into("<HH",raw,48,1,0)
            raw[11] = 8
        (t/label).write_bytes(raw)
    for m,log in (("Cases","cases"),("GroupedCases","group"),("MainCases","main")):
        got = run([lean,"-DwarningAsError=true",f"{m}.lean"])
        assert got == (here/f"{log}.log").read_text(), got
    qualified = sorted(t.glob("qualified-*"))
    assert len(qualified) == 6
    for q in qualified:
        output = (t/q.name.replace("qualified-","issued-")).read_bytes()
        assert q.read_bytes() == output
        print(q.name,sha(output))
    if a.timing:
        print(run([lean,"-DwarningAsError=true","Bench.lean"]),end="")
