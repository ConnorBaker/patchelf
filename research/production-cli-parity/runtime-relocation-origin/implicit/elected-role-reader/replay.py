"""Compile the row-level source certificates and replay the unchanged command/guest probes."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import resource
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for name in ("project","sdk","sources","canonical","qemu","sysroot","out"):
    p.add_argument("--"+name,type=Path,required=True)
a = p.parse_args()
here,pr,sdk = Path(__file__).resolve().parent,a.project.resolve(),a.sdk.resolve()
out = a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
obj = out/"olean"
obj.mkdir()
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
env = {k:os.environ[k] for k in ("HOME","PATH")}
env["LEAN_PATH"] = os.pathsep.join(map(str,(obj,pr/".lake/build/lib/lean",pr/".lake/packages/Cli/.lake/build/lib/lean")))
lean = [sdk/"bin/lean","-DwarningAsError=true","-DmaxHeartbeats=200000"]
assert subprocess.check_output(["git","-C",pr,"rev-parse","HEAD:lean"],text=True).strip() == "43216bf1ce6f4e395fb7b3deabad0adbcd578206"
for name in ("RoleSource","RelocationRoles","OneRel","OneRelMain"):
    subprocess.run([*lean,"-o",obj/(name+".olean"),name+".lean"],cwd=here/"proofs",env=env,check=True)
sources = [a.sources.resolve()/k for k in ("real-live","nominal-live","both","neither")]
witness = subprocess.check_output([*lean,"--run",here/"proofs/OneRelMain.lean",*sources],env=env,text=True)
assert witness == (here/"observed/source-witness.txt").read_text()
saved = json.loads((here/"observed/fallback.json").read_text())
for module,key in [("Inspect","observations"),("Retain","retain")]:
    file = out/(module+".lean")
    prefix = "3bd74e95:research/production-cli-parity/runtime-relocation-origin/implicit/active-program-table/"
    file.write_bytes(subprocess.check_output(["git","-C",pr,"show",prefix+module+".lean"]))
    actual = subprocess.check_output([*lean,"--run",file,*sources],env=env,text=True)
    assert actual == saved[key], (module,actual)
exe = pr/".lake/build/bin/patchelf"
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def guest(f):
    return subprocess.run([a.qemu,"-L",a.sysroot,f],env=env,capture_output=True,timeout=20).returncode
for src in [*sources, *(a.canonical.resolve()/k for k in ("base-disjoint-yy","spare-alias-yy"))]:
    case = saved["cases"][src.name]
    assert sha(src) == case["source"] and guest(src) == case["guest"]
    changed = src.with_name(src.name+"-intervene")
    if "intervened_guest" in case:
        assert sha(changed) == case["intervened"] and guest(changed) == case["intervened_guest"]
    dst = out/(src.name+"-set")
    dst.write_bytes(b"sentinel")
    run = subprocess.run([exe,"--set-rpath","yy/bbb","--output",dst,src],env=env,capture_output=True,timeout=20)
    assert run.returncode == case["public_exit"] and run.stderr.decode().strip() == case["diagnostic"]
    assert sha(dst) == case["dest"] and sha(src) == case["source"]
    if run.returncode == 0:
        dst.chmod(0o755)
        assert guest(dst) == case["edited_guest"]
        assert subprocess.check_output([exe,"--print-rpath",dst],env=env,text=True).strip() == case["edited_path"]
print("Verified the role and operand proofs, four crossed sources, and two ordinary command successes.")
