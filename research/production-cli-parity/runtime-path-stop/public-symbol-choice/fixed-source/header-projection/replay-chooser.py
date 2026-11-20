"""Apply the same header factoring to the broader checked chooser's verified clean cone."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

here = Path(__file__).resolve().parent
strong = here.parent.parent / "fixed-source-meaning"
base, sdk, work = map(Path.resolve,map(Path,sys.argv[1:]))
work.mkdir(parents=True,exist_ok=False)
src = work / "src"
lib = work / "lib"
lib.mkdir()
with tarfile.open(strong/"sources.tar.gz") as t:
    t.extractall(src,filter="data")
with tarfile.open(here/"changes.tar.gz") as t:
    for n in ["RoleNameInputs.lean","RuntimeStopPayload.lean","StopViewRead.lean"]:
        (src/n).write_bytes(t.extractfile(n).read())
section = src/"NameSectionAdmission.lean"
original = section.read_text()
start = original.index("  have orig : (header")
end = original.index("  have ff :=",start)
section.write_text((original[:start]+original[end:]).replace("header_view next","view_after reading license")
                   .replace("import RuntimeStopPayload","import StopViewRead"))
record = json.loads((here / "checked-chooser.json").read_text())
env = os.environ|{"PATH":str(sdk/"bin")+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(lib)+os.pathsep+str(base/"lib")}
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
for m in record["order"]:
    r = record["recompiled"][m]
    source = src / (m+".lean")
    assert sha(source)==r["source"],m
    deps = subprocess.check_output([sdk/"bin/lean","--deps",source],env=env,text=True).splitlines()
    assert [sha(Path(d)) for d in deps]==[h for _,_,h in r["edges"]],m
    obj = lib/(m+".olean")
    subprocess.run([sdk/"bin/lean","-DwarningAsError=true","--root",src,"-o",obj,source],cwd=src,env=env,check=True)
    assert sha(obj)==r["artifact"],m
subprocess.run([sdk/"bin/leanchecker","SourceRoleRemoval"],env=env,check=True)
cases = json.loads((strong/"cases.json").read_text())
inputs = [base/"inputs"/r["file"] for r in cases]
for r,f in zip(cases,inputs):
    assert sha(f)==r["source"],f
out = work/"outputs"
lines = subprocess.check_output([sdk/"bin/lean","--run",src/"RoleRemovalCases.lean",out,*inputs],env=env,text=True).splitlines()
for row,line in zip(cases,lines,strict=True):
    i,p,decision,*values=line.split("\t")
    assert Path(p).name==row["file"] and decision==row["sourceDecision"] and values==row["observed"]
    for role,h in row["emitted"].items():
        f=out/(i+"-"+role)
        assert (sha(f) if f.exists() else None)==h
print(f'{len(cases)} matched semantic outcomes, all three source/chooser output variants')
