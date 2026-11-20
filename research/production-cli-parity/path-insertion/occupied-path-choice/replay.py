"""Build the candidate on the existing verified production754 and its public72 proof closure."""
import argparse
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for key in ["sdk","product","parent","out","true"]:
    p.add_argument("--"+key,required=True,type=Path)
args=p.parse_args()
here=Path(__file__).resolve().parent
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=False)
obj=out/"olean"; obj.mkdir()
src=here/"src"; sdk=args.sdk.resolve(); product=args.product.resolve(); parent=args.parent.resolve()
lean=sdk/"bin/lean"
exe=product/".lake/build/bin/patchelf"
paths=[obj,parent/"olean",product/".lake/build/lib/lean",product/".lake/packages/Cli/.lake/build/lib/lean"]
env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,paths))}
assert subprocess.check_output(["git","-C",product,"rev-parse","HEAD"],text=True).strip()=="7542460b78d13a292866e8bec077e867fa9baf2f"
def sha(file): return hashlib.sha256(file.read_bytes()).hexdigest()
strict=[lean,"-DwarningAsError=true","-DmaxHeartbeats=200000"]
bindings={}
for name in ["OccupiedPath","OccupiedMain","BackingLength","ObserveOccupied","ProgramExtent","QualifiedOccupied"]:
    f=name+".lean"; artifact=obj/(name+".olean")
    deps=subprocess.check_output([*strict,"--deps",f],cwd=src,env=env,text=True).splitlines()
    subprocess.run([*strict,"-o",artifact,f],cwd=src,env=env,check=True)
    bindings[name]={"source":sha(src/f),"artifact":sha(artifact),"imports":{Path(d).name:sha(Path(d)) for d in deps}}
(out/"bindings.json").write_text(json.dumps(bindings,indent=2)+"\n")
seed=args.true.resolve()
assert sha(seed)=="a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88"
orig=seed.read_bytes()
base=out/"base";base.mkdir()
for name,pt,sht in [("complete-terminator",448,512),("partial-padding",449,512),("split-padding",1088,512),("both-short",448,448),("both-spare",464,464),("unequal-spare",464,512),("original",512,512)]:
    b=bytearray(orig); struct.pack_into("<QQ",b,320,pt,pt);struct.pack_into("<Q",b,67376,sht)
    (base/name).write_bytes(b)
samples=out/"cases"
subprocess.run([sys.executable,here/"controls/fixtures.py",base,samples],check=True)
b=bytearray((samples/"records").read_bytes());struct.pack_into("<QQ",b,320,464,464)
(samples/"records464").write_bytes(b)
raw=out/"bytes"; raw.write_bytes(b"\xff")
cases=[(n,None) for n in ["complete-terminator","partial-padding","split-padding","both-short","both-spare","unequal-spare","original","records","opaque","callback"]]
cases += [("callback",1),("callback",0),("unequal-spare",0),("partial-padding",1),("records464",None),("records464",1)]
results={}
for name,lane in cases:
    source=samples/name; digest=sha(source)
    label=name+("-"+str(lane) if lane is not None else "")
    dest=out/(label+".elf"); proof=out/(label+".certified")
    cmd=[*strict,"--run","OccupiedMain.lean",source,raw,dest]
    if lane is not None:cmd.append(str(lane))
    result=subprocess.run(cmd,cwd=src,env=env,capture_output=True,text=True)
    checked={k:v for k,v in env.items() if k!="OCCUPIED_LANE"}
    checked.update(OCCUPIED_INPUT=str(source),OCCUPIED_OUTPUT=str(proof),OCCUPIED_REQUEST=str(raw))
    if lane is not None:checked["OCCUPIED_LANE"]=str(lane)
    witness=subprocess.run([*strict,"OccupiedCheck.lean"],cwd=src,env=checked,capture_output=True,text=True)
    expected=(name not in ("both-short","records","opaque") and not (name=="callback" and lane==0))
    assert (result.returncode==0)==(witness.returncode==0)==expected,(label,result.stderr,witness.stdout,witness.stderr)
    rec={"source":digest,"accepted":expected}
    if expected:
        assert sha(dest)==sha(proof)
        assert subprocess.check_output([exe,"--print-rpath",dest])==b"\xff\n"
        dest.chmod(0o755); code=None if name=="records464" else subprocess.run([dest]).returncode
        assert code==(None if name=="records464" else 2 if name=="callback" and lane is None else 1 if name=="callback" else 0)
        rec.update(output=sha(dest),size=dest.stat().st_size,native_exit=code,source_extent=struct.unpack_from("<Q",source.read_bytes(),320)[0],output_extent=struct.unpack_from("<Q",dest.read_bytes(),320)[0])
    else:
        assert not dest.exists() and not proof.exists()
        rec.update(public_error=result.stderr.strip(),source_error=witness.stdout.strip()+witness.stderr.strip())
    assert sha(source)==digest
    results[label]=rec
(out/"results.json").write_text(json.dumps(results,indent=2)+"\n")
print("Verified",len(bindings),"source modules and",len(cases),"paired source-witness/command cases")
