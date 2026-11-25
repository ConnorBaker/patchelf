"""Materialize a named isolated editor and proof distribution from the selected commit."""
import argparse
import io
import os
from pathlib import Path
import subprocess
import tarfile

HERE=Path(__file__).resolve().parent
ROOT=next(p for p in HERE.parents if (p/"editor/proofs/CallbackPublic.lean").exists() or (p/"editor/tests/program_headers.py").exists())
PIN="84afd16543d37709cacffd22b4c649c59af77f24"
STEPS={
    "selected":[],
    "always":[("always.patch",1)],
    "unified":[("resource.patch",1)],
    "guarded":[("resource.patch",1),("guard-on-resource.patch",1)],
    "packed":[("../observed-writes/candidate.patch",2),("../feasible-prefix/projected.patch",2)],
    "combined":[("../observed-writes/candidate.patch",2),("../feasible-prefix/projected.patch",2),("on-projected.patch",1)]}

def materialize(work,variant):
    b=subprocess.check_output(["git","archive",PIN,"editor"],cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(b)) as t:t.extractall(work,filter="data")
    e=work/"editor"
    for name,strip in STEPS[variant]:
        subprocess.run(["patch","-s",f"-p{strip}","-i",(HERE/name).resolve()],cwd=e,check=True)
    return e

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__);a.add_argument("variant",choices=STEPS);a.add_argument("new_directory",type=Path)
    a.add_argument("--public",action="store_true");args=a.parse_args()
    work=args.new_directory.resolve();work.mkdir()
    e=materialize(work,args.variant)
    sdk=Path(os.environ.get("LEAN_SDK_BIN",Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))
    env=os.environ|{"PATH":str(sdk)+":"+os.environ["PATH"]}
    subprocess.run(["lake","build","patchelf"],cwd=e,env=env,check=True)
    if args.public:
        deps=e/"proofs/.lake/packages";deps.mkdir(parents=True,exist_ok=True)
        installed=ROOT/"editor/proofs/.lake/packages/batteries"
        if installed.exists(): (deps/"batteries").symlink_to(installed)
        subprocess.run(["lake","-d","proofs","build","+CallbackPublic:olean"],cwd=e,env=env,check=True)
