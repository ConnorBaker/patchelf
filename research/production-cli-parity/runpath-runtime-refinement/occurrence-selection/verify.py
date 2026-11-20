"""Check all-input occurrence laws and the actual eight-case public comparison."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import hashlib

ap = argparse.ArgumentParser(description=__doc__)
for k in ("product","sdk","rows","qemu","sysroot","out"):
    ap.add_argument("--"+k, type=Path, required=True)
a = ap.parse_args()
here = Path(__file__).resolve().parent
pr, sdk, rows, out = [p.resolve() for p in (a.product,a.sdk,a.rows,a.out)]
out.mkdir(parents=True,exist_ok=False)
assert subprocess.check_output(["git","-C",pr,"rev-parse","HEAD:lean"],text=True).strip() == "a9b58ac1de97fc229c45852d131febb80a433104"
env = {k:os.environ[k] for k in ("HOME","PATH")}
env["LEAN_PATH"] = os.pathsep.join(map(str,(out,pr/".lake/build/lib/lean",pr/".lake/packages/Cli/.lake/build/lib/lean")))
compiler = [sdk/"bin/lean","-DwarningAsError=true","-DmaxHeartbeats=200000"]
for m in ("Incidence","RowFields","PathOccurrences","PathResult"):
    subprocess.run([*compiler,"-o",out/(m+".olean"),m+".lean"],cwd=here/"proofs",env=env,check=True)
expected = json.loads((here/"observed/producer-eight.json").read_text())["results"]
for prov in ("a","b"):
    (out/prov).symlink_to(rows/prov,target_is_directory=True)
exe = pr/".lake/build/bin/patchelf"
for key,result in expected.items():
    source,desired = key.split("-")
    dst = out/key
    subprocess.run([exe,"--set-rpath","$ORIGIN/"+desired,"--output",dst,rows/source],env=env,check=True)
    assert hashlib.sha256(dst.read_bytes()).hexdigest() == result["sha256"]
    assert subprocess.check_output([exe,"--print-rpath",dst],env=env).decode().strip() == result["physical_print"]
    dst.chmod(0o755)
    assert subprocess.run([a.qemu,"-L",a.sysroot,dst],env=env).returncode == result["guest"]
extra = out/"extra-controls"
extra.mkdir()
prefix = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/"
for name in ("read-origins.py","distinct-indices.py"):
    (extra/name).write_bytes(subprocess.check_output(["git","-C",pr,"show","34cb04c6:"+prefix+name]))
cmd = [sys.executable,extra/"distinct-indices.py",rows/"aa",out/"distinct",a.qemu,a.sysroot,exe]
actual = json.loads(subprocess.check_output(cmd,env=env))
saved = json.loads((here/"observed/separate-indices.json").read_text())
for key in ("nominal","mapped","source","cases"):
    assert actual[key] == saved[key]
print("Verified four proof modules, eight normal commands, and the separate 31/42-index choice.")
