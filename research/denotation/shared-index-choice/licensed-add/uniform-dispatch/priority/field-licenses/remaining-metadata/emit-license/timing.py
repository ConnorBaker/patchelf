"""Measure complete runFlags calls, including output/permission handling or its refusal."""
from pathlib import Path
import argparse
import json
import os
import re
import runpy
import subprocess
import tempfile

here=Path(__file__).resolve().parent
assignment=here.parent/"assignment"; field=assignment.parents[1]; uniform=assignment.parents[3]
old=runpy.run_path(str(field/"cases.py"))
suite=runpy.run_path(str(assignment/"cases.py"))
ap=argparse.ArgumentParser(description=__doc__)
for key in ("lean","original","before","after"): ap.add_argument(key,type=lambda x:Path(x).resolve())
a=ap.parse_args(); b=a.original.read_bytes();two=old["widen"](b); result={}
with tempfile.TemporaryDirectory(prefix="add-span-time-") as t:
    w=Path(t)
    for label,data,arg,rc,count in [
        ("field",b,"x",0,5), ("extent",suite["BASE"]["move"](b,208),"x",0,5),
        ("payload",suite["payload_watch"](b),"x",0,5), ("nix",old["nix"].read_bytes(),"$ORIGIN/../lib",0,5),
        ("negative-two",two,"x",1,3),("negative-big",two+bytes(2**21),"x",1,3)]:
        inp=w/"input";inp.write_bytes(data);result[label]={};outcomes=[]
        tiers=[("start",a.before),("csimp",a.after)]
        if label in ("extent","nix"):tiers.reverse()
        for key,tier in tiers:
            dest=w/key;dest.write_bytes(b"sentinel"); stamp=dest.stat()
            p=subprocess.run([a.lean,"--run",uniform/"Time.lean",inp,dest,arg,str(count)],
                env=os.environ | {"LEAN_PATH":str(tier)},check=True,capture_output=True,text=True)
            rows=[(int(s),int(ns)) for s,ns in re.findall(r"\((\d+), (\d+)\)",p.stdout)]
            assert len(rows)==count and all(s==rc for s,_ in rows) and inp.read_bytes()==data
            outputs=dest.read_bytes()
            if rc:
                assert outputs==b"sentinel" and (dest.stat().st_mode,dest.stat().st_mtime_ns)==(stamp.st_mode,stamp.st_mtime_ns)
                assert p.stderr.strip().splitlines()==["patchelf: ADD placements disagree with original package observations"]*count
            else: assert not p.stderr
            outcomes.append(outputs);result[label][key]=[ns for _,ns in rows]
        assert outcomes[0]==outcomes[1]
print(json.dumps(result,indent=2))
