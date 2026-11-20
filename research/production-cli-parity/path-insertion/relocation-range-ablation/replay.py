"""Rebuild both research alternatives on an established, consistent 091 proof parent."""
from argparse import ArgumentParser
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
parser = ArgumentParser(description=__doc__)
for arg in ("parent","project","sdk","out"):
    parser.add_argument("--"+arg,type=Path,required=True)
args = parser.parse_args()
here = Path(__file__).resolve().parent
out, parent, project, sdk = map(Path.resolve,(args.out,args.parent,args.project,args.sdk))
out.mkdir(parents=True,exist_ok=False)
sources = parent/"src"
records = json.loads((here/"observed/bindings.json").read_text())
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
assert subprocess.check_output(["git","-C",project,"rev-parse","HEAD"],text=True).strip()==records["production"]
strict = [sdk/"bin/lean","-DwarningAsError=true","-DmaxHeartbeats=200000"]
def setup(name):
    folder=out/name
    folder.mkdir()
    (folder/"olean").mkdir()
    paths=[folder/"olean",parent/"olean",project/".lake/build/lib/lean",project/".lake/packages/Cli/.lake/build/lib/lean"]
    env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,paths))}
    return folder,env
def compile(folder,env,files):
    for name in files:
        subprocess.run([*strict,"-o",folder/"olean"/(name+".olean"),name+".lean"],cwd=folder,env=env,check=True)
minimal,env=setup("minimal")
modules=list(records["minimal_parent_to_alternative"])
for n in modules:
    shutil.copy2(sources/(n+".lean"),minimal)
subprocess.run(["patch","-p1","-i",here/"minimal.patch"],cwd=minimal,check=True)
compile(minimal,env,modules)
folder,env=setup("projected")
for source in (here/"projected").glob("*.lean"):
    shutil.copy2(source,folder)
compile(folder,env,["ProjectedBacking","ProjectedRoom","ProjectedJoin"])
subprocess.run(["python3",here/"controls/edges.py","/usr/bin/true",folder],check=True)
fixtures=[Path("/usr/bin/true"),Path("/usr/bin/apt"),*sorted(folder.glob("*.elf"))]
for sample in fixtures:
    assert sha(sample)==records["query_fixtures"][sample.name]
    actual=subprocess.check_output([*strict,"--run","RoomRead.lean"],cwd=folder,env={**env,"ROLE_FILE":str(sample)},text=True)
    (out/(sample.name+".txt")).write_text(actual)
    assert actual==(here/"observed"/(sample.name+".txt")).read_text(),sample.name
overlap=folder/"overlap"
target=folder/"overlap-out"
subprocess.run(["python3",here/"controls/prepare.py","/usr/bin/true",overlap],check=True)
subprocess.run([project/".lake/build/bin/patchelf","--set-rpath","$ORIGIN/lib","--output",target,overlap],check=True)
expected=json.loads((here/"observed/equal-overlap.json").read_text())
assert (sha(overlap),sha(target))==(expected["source"],expected["target"])
check=subprocess.check_output([*strict,"--run",here/"controls/Overlap.lean",overlap,target],env=env,text=True)
assert check.strip()==expected["source_qualifier"],check
print("Both alternatives compile, all five range comparisons match, and the equal-byte overlap publishes.")
