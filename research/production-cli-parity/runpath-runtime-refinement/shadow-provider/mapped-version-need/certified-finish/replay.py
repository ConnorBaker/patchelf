"""Rebuild the selected research closure and run the actual versioned repair cases."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path

import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("repo","product","sdk","out"):
    parser.add_argument("--"+arg, required=True, type=Path)
args = parser.parse_args()
repo, product, sdk, out = [v.resolve() for v in (args.repo,args.product,args.sdk,args.out)]
here = Path(__file__).resolve().parent
out.mkdir(parents=True,exist_ok=False)
lib = product/"lean/.lake/build/lib/lean"
subprocess.run(["cp","-as",lib/"Patchelf",out/"Patchelf"],check=True)
assert subprocess.check_output(["git","-C",product,"rev-parse","HEAD:lean"],text=True).strip() == "c7cb8ead2cfa688530cbf3ac4cf1cbf0984dc3ed"
assert "f72c35b3f637" in subprocess.check_output([sdk/"lean","--version"],text=True)
env = {k:os.environ[k] for k in ("HOME","PATH")}
env["PATH"] = str(sdk)+os.pathsep+env["PATH"]
env["LEAN_PATH"] = os.pathsep.join(map(str,(out,lib,product/"lean/.lake/packages/Cli/.lake/build/lib/lean")))
lean = [sdk/"lean","-j1","-DmaxHeartbeats=200000","-DwarningAsError=true"]
def from_git(ref,path):
    return subprocess.check_output(["git","-C",repo,"show",ref+":"+path])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
modules = []
def build(name, ref=None, prefix=None):
    src = out/(name+".lean")
    obj = src.with_suffix(".olean")
    assert not src.exists() and not obj.exists()
    src.write_bytes(from_git(ref,prefix+"/"+name+".lean") if ref else (here/"source"/src.name).read_bytes())
    deps = subprocess.check_output([*lean,"--deps",src],env=env,cwd=out,text=True).splitlines()
    subprocess.run([*lean,"-o",obj,name+".lean"],env=env,cwd=out,check=True)
    modules.append(dict(module=name,source=sha(src),olean=sha(obj),imports={Path(x).name:sha(Path(x)) for x in deps}))
base = "research/production-cli-parity"
runpath = base+"/runpath-runtime-refinement"
gnu = runpath+"/shadow-provider/mapped-version-need"
pht = base+"/runtime-relocation-origin/implicit"
build("PathIndexReadback","ed82802ed71177c59e77620cc214dfb0b723b361",runpath+"/dual-index-source-law")
for m in ("Patchelf/Elf/ClassViewFrame","Patchelf/Elf/ClassDynamicReadback","MappedTableFrame","MappedTableCapture"):
    build(m,"0ac8d765",pht+"/mapped-provider-frame")
for m in ("NoteMemoryView","MappedElection"):
    build(m,"bfa306be",pht+"/provider-string-roles/selector")
for m in ("LinkedStringFrame","StringRolesFrame","StringRolesCapture","MappedRelocationExtent"):
    build(m,"bfa306be",pht+"/provider-string-roles")
for m in ("VersymFields","PltDemand","VersymFrame","VersymReplay","VersymCapture"):
    build(m,"a400df31",gnu+"/versym-source-frame")
for m in ("RoleSource","RelocationRoles"):
    build(m,"feaca1e9",pht+"/elected-role-reader/proofs")
for m in ("RoleFrame","CandidateOperands"):
    build(m,"2db51538",gnu+"/provider-operands")
build("RepairWords","d40f6146",gnu+"/repair-source-equation")
for m in ("SourceAssignments","GroupRead","SingletonRole","GroupTransport","SourceGroup","VersionGuards","CheckedRepair","CheckedMeaning","LinkedRequirements","FinishReadback","FinishSource","FinishCertified","CertifiedMain"):
    build(m)
(out/"compiled.json").write_text(json.dumps(modules,indent=2)+"\n")
subprocess.run([sdk/"leanchecker","-v","FinishCertified","CertifiedMain"],cwd=out,env=env,check=True)
src = bytearray(gzip.decompress(from_git("d40f6146",gnu+"/repair-source-equation/operative.elf.gz")))
assert src[0x6fcc:0x6fd4] == bytes.fromhex("ffffff6f01000000")
(out/"operative").write_bytes(src)
src[0x6fd0] = 0
(out/"zero").write_bytes(src)
exe = product/"lean/.lake/build/bin/patchelf"
cases=[]
for name in ("operative","zero"):
    source=out/name
    original=sha(source)
    target=out/(name+".certified")
    subprocess.run([*lean,"--run","CertifiedMain.lean","fitted",source,"libchoice.so","other.so",target],cwd=out,env=env,check=True)
    actual=out/(name+".public")
    subprocess.run([exe,"--replace-needed","libchoice.so","other.so","--output",actual,source],cwd=out,env=env,check=True)
    expected={"operative":"01b49465ec10891c7e5c1e7865032224b20085d24dc1db3bae150cc0eed02957","zero":"19529ecf60f0a316d03989d18b522b56f7dd5cb99743ce081aa7be3d796a7695"}[name]
    assert sha(target) == sha(actual) == expected and sha(source) == original
    cases.append(dict(name=name,source=original,output=expected))
sentinel=out/"refusal"
sentinel.write_bytes(b"unchanged")
r=subprocess.run([*lean,"--run","CertifiedMain.lean","stored",out/"operative","libchoice.so","other.so",sentinel],cwd=out,env=env,capture_output=True,text=True)
assert r.returncode==1 and "source dependency strings disagree" in r.stderr and sentinel.read_bytes()==b"unchanged",r
print(json.dumps(dict(cases=cases,stored_refusal=r.stderr.strip(),compiled=len(modules)),indent=2))
