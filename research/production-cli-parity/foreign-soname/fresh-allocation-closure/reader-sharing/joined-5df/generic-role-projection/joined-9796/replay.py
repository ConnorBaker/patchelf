"""Rebind the SONAME, NEEDED and path roots to the verified 9796 production checkout."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
for key in ("parent","normal","production","sdk","out","stored-cases","fresh-cases","needed-arm","needed-s390","core-runners","path-driver","path-cases"):
    ap.add_argument("--"+key,type=lambda s: Path(s).resolve(),required=key in ("parent","production","sdk","out"))
a = ap.parse_args()
read = lambda f: json.loads(gzip.decompress(f.read_bytes()))
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
old = read(here.parent/"bindings.json.gz")["nodes"]
records = read(here/"bindings.json.gz")
nodes = records["nodes"]
facets = read(here/"facets.json.gz")
assert {m for m,v in old.items() if v["owner"]=="research"}=={m for m,v in nodes.items() if v["owner"]=="research"}
owned = {m for m,r in nodes.items() if r["owner"]=="research"}
lib = a.production/"lean/.lake/build/lib/lean"
cli = a.production/"lean/.lake/packages/Cli"
clib = cli/".lake/build/lib/lean"
lean = a.sdk/"bin/lean"
assert subprocess.check_output(["git","-C",a.production,"rev-parse","HEAD"],text=True).strip()=="9796eb3df7ea874e93b056363d0a923040bc7790"
assert sha(a.production/"lean/.lake/build/bin/patchelf")=="28cb0ca5fd6a68f67b38cd331443615b4d7b774a1bdf6afa513061404d9a5fb4"
assert subprocess.check_output(["git","-C",cli,"rev-parse","HEAD"],text=True).strip()=="7802da01beb530bf051ab657443f9cd9bc3e1a29"
assert "version 4.29.1," in subprocess.check_output([lean,"--version"],text=True)
a.out.mkdir()
normal = a.normal
if normal is None:
    normal = a.out/"normal-sources"
    normal.mkdir()
    with tarfile.open(here.parent/"normal-sources.tar.gz") as tar:
        for member in tar:
            assert member.isfile() and member.name==Path(member.name).name
            (normal/member.name).write_bytes(tar.extractfile(member).read())
stage = a.out/"proof"
obj = stage/"olean"
obj.mkdir(parents=True)
for m in nodes.keys()-owned:
    r = nodes[m]
    src,art = (cli,clib) if r["owner"]=="Cli" else (a.production/"lean",lib)
    assert sha(src/(m+".lean"))==r["sha256"],m
    for ext,h in facets[m].items():
        assert sha(art/(m+ext)) == h,(m,ext)
for f in lib.rglob("*"):
    rel = f.relative_to(lib); to=obj/rel
    if f.is_dir(): to.mkdir(exist_ok=True)
    elif not any(rel.as_posix().startswith(m+".") for m in owned):
        to.symlink_to(f)
@cache
def can_reuse(m):
    return m in old and old[m]==nodes[m] and all(can_reuse(k) for k in nodes[m]["deps"])
done=set()
for m in owned:
    name=m+".lean"
    baseline = a.parent/name
    art = a.parent/"olean"
    if m in old:
        assert sha(baseline)==old[m]["sha256"],m
    changed=here/"changed"/name
    src=stage/name
    src.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(changed if changed.is_file() else baseline,src)
    assert sha(src)==nodes[m]["sha256"],m
    if can_reuse(m) and (art/(m+".olean")).is_file():
        for ext,h in facets[m].items():
            f=art/(m+ext)
            assert sha(f)==h,(m,ext)
            (obj/(m+ext)).symlink_to(f)
        done.add(m)
flags=["-j1","-DwarningAsError=true","-DmaxHeartbeats=200000"]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(obj,clib))))
def compile_one(m):
    subprocess.run([lean,*flags,"-o",obj/(m+".olean"),stage/(m+".lean")],env=env,cwd=stage,check=True)
    for ext,h in facets[m].items():
        assert sha(obj/(m+ext))==h,(m,ext)
print(f"{len(done)} unchanged research ancestors, {len(owned-done)} research reverse clients",flush=True)
with ThreadPoolExecutor(max_workers=3) as pool:
    while todo:=owned-done:
        ready=sorted(m for m in todo if (set(nodes[m]["deps"])&owned)<=done)
        assert ready
        list(pool.map(compile_one,ready));done.update(ready)
aud=subprocess.check_output([lean,*flags,here/"Audit.lean"],cwd=stage,env=env)
assert aud==(here/"audit.txt").read_bytes(),aud
report=a.out/"bindings.json.gz"
subprocess.run([sys.executable,here/"inventory.py",stage,a.production,a.sdk,report],check=True)
assert read(report)==records
if a.stored_cases:
    driver=here.parents[2]/"VerifySoname.lean"
    shutil.copyfile(driver,stage/driver.name)
    subprocess.run([lean,*flags,"-o",obj/"VerifySoname.olean",stage/driver.name],env=env,cwd=stage,check=True)
for table,driver,expected in [(a.stored_cases,here.parents[2]/"EvalCommand.lean","stored.tsv"),
                              (a.fresh_cases,here.parents[3]/"EvalFresh.lean","fresh.tsv")]:
    if table:
        output=subprocess.check_output([lean,*flags,driver],env=dict(env,SONAME_CASES=str(table)),cwd=stage)
        assert output==(here.parents[2]/expected).read_bytes()

if any((a.needed_arm,a.needed_s390,a.core_runners)):
    if not all((a.needed_arm,a.needed_s390,a.core_runners)):
        ap.error("supply both prepared NEEDED inputs and the core runner source directory")
    inputs=[a.needed_arm,a.needed_s390]
    assert [sha(f) for f in inputs]==[
        "b1ea5ec7a9ea7915a1ecf04484c89458ae5798289a2959357f9d51862b43254c",
        "af70cf66619580d7724268f0aa941d890aac49f3c1b0ba53aac393b60769a0b0"]
    for m in ("Qualify","QualifyRemoval","QualifyNoop","QualifyNormal"):
        driver=(normal if m=="QualifyNormal" else a.core_runners)/(m+".lean")
        output=subprocess.check_output([lean,*flags,"--run",driver,*inputs],cwd=stage,env=env,text=True)
        for arch,src in zip(["ARM","S390"],inputs):
            output=output.replace(str(src),arch)
        assert output==(here.parent/"needed-qualification"/(m+".txt")).read_text(),m
    shutil.copyfile(normal/"CoreOutputs.lean",obj/"CoreOutputs.lean")
    dest=a.out/"normal-needed"
    subprocess.run([sys.executable,normal/"native.py","--exe",a.production/"lean/.lake/build/bin/patchelf",
                    "--lean",lean,"--imports",obj,"--cli-imports",clib,"--arm",inputs[0],
                    "--s390",inputs[1],"--out",dest],check=True)
    assert json.loads((dest/"report.json").read_text())==read(here/"needed-native.json.gz")

if a.stored_cases:
    table={row[0]:Path(row[1]) for line in a.stored_cases.read_text().splitlines() if (row:=line.split("\t"))}
    for case in json.loads((here.parents[1]/"identity-controls.json").read_text()):
        src=table[case["case"]]
        assert sha(src)==case["source"]
        q=subprocess.run([lean,*flags,"--run",here.parents[1]/"IdentityWitness.lean",src,case["text"]],
                         cwd=stage,env=env,capture_output=True,text=True)
        assert (q.returncode,q.stdout.strip(),q.stderr.strip())==(case["code"],case["stdout"],case["stderr"])
if a.path_driver or a.path_cases:
    if not (a.path_driver and a.path_cases):
        ap.error("supply both the path driver and the generated path fixture directory")
    profile=json.loads((here.parents[1]/"path-controls.json").read_text())
    assert sha(a.path_driver)==profile["driver"]
    editor=a.production/"lean/.lake/build/bin/patchelf"
    assert sha(editor)=="28cb0ca5fd6a68f67b38cd331443615b4d7b774a1bdf6afa513061404d9a5fb4"
    for outcome,label in [("positive","header-ident"),("negative","index-conflict")]:
        case=profile[outcome]
        src=a.path_cases/label
        assert sha(src)==case["input"]
        q=subprocess.run([lean,*flags,"--run",a.path_driver,src,profile["request"]],cwd=stage,env=env,
                         capture_output=True,text=True)
        assert q.returncode==case.get("sourceStatus",0)
        assert q.stdout+q.stderr==case.get("sourceLog",case.get("sourceDiagnostic"))
        out=a.out/(label+" output")
        sentinel=b"PRESERVE\n"
        out.write_bytes(sentinel)
        q=subprocess.run([editor,"--set-rpath",profile["request"],"--output",out,src],capture_output=True,text=True)
        assert q.returncode==case.get("commandStatus",0) and sha(src)==case["input"]
        if outcome=="positive":
            assert sha(out)==case["out"]
        else:
            assert out.read_bytes()==sentinel and q.stderr==case["commandDiagnostic"]
