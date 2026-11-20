"""Rebuild the changed proof closure on the three compatible, pinned parent layers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ("sdk","repo","base","upper","roles"):
    parser.add_argument("--"+key,type=Path,required=True)
parser.add_argument("--fixtures",type=Path)
parser.add_argument("--public-cases",action="store_true")
a=parser.parse_args()
here=Path(__file__).resolve().parent
fit=here.parent.parent
sdk=a.sdk.resolve()/"bin"
base=a.base.resolve()
upper=a.upper.resolve()
roles=a.roles.resolve()
pins=json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
expected=json.loads((here/"results.json").read_text())

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def rel(n,ext):
    return Path(*n.split(".")).with_suffix(ext)

with tempfile.TemporaryDirectory(prefix="callback-version-pools-") as temp:
    tmp=Path(temp)
    dirs=[tmp,roles,upper,base/"lib"]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,dirs)))
    def run(cmd, **kwargs):
        return subprocess.run(cmd,cwd=tmp,env=env,check=True,**kwargs)
    def find(n,ext,locations):
        return next(p/rel(n,ext) for p in locations if (p/rel(n,ext)).is_file())
    def compile_module(n):
        source=tmp/(n+".lean")
        if not source.exists():
            if n=="VersionNameUse":
                path=a.repo.resolve()/expected["lookupSource"]
            else:
                path=find(n,".lean",[here,here.parent,fit/"fitting-rights",fit/"combined-support",
                                      fit/"combined-support/runtime-prefix",base/"src"])
            source.write_bytes(path.read_bytes())
        if n in ("LinkedNamesHeld","ShiftedRole"):
            patch=(here.parent/"visibility.patch") if n=="LinkedNamesHeld" else (here/"shift.patch")
            run(["patch","-s",str(source),"-i",str(patch)])
        assert sha(source)==pins[n]["source"],n
        run([sdk/"lean","-DwarningAsError=true","-o",n+".olean",source.name])
        assert sha(tmp/(n+".olean"))==pins[n]["olean"],n
        deps=run([sdk/"lean","--deps",source.name],text=True,capture_output=True).stdout.splitlines()
        edges={}
        for candidate in map(Path,deps):
            owner=next((d for d in dirs if candidate.is_relative_to(d)),None)
            if owner is None:
                assert candidate.is_relative_to(sdk.parent)
            else:
                mod=".".join(candidate.relative_to(owner).with_suffix("").parts)
                edges[mod]=sha(candidate)
        assert edges==pins[n]["direct"],n

    for n in expected["compileOrder"]:
        compile_module(n)
    for n,data in pins.items():
        source=find(n,".lean",[tmp,roles,upper,base/"src"])
        obj=find(n,".olean",dirs)
        assert (sha(source),sha(obj))==(data["source"],data["olean"]),n
        assert all(pins[k]["olean"]==v for k,v in data["direct"].items()),n
    for n in ("CallbackPool","CallbackFittingPool","SplitDemandLicense","FullRoleDemands","CheckDemands"):
        run([sdk/"leanchecker",n])
    tail=run([sdk/"lean","--run","PoolTail.lean"],text=True,capture_output=True)
    assert tail.stdout.strip()==expected["poolTail"]
    if a.fixtures:
        fixtures=a.fixtures.resolve()
        for name,digest in expected["inputs"].items():
            assert sha(fixtures/name)==digest,name
        for k in ("cli","lib"):
            for m in ("default","forced"):
                for driver in (["SplitCases","WholeCases"] if a.public_cases else ["SplitCases"]):
                    output=run([sdk/"lean","--run",driver+".lean",fixtures/(k+"-cached"),fixtures/k/"request",m],
                               text=True,capture_output=True)
                    assert output.stdout.strip()==expected[driver][k+"-"+m]
