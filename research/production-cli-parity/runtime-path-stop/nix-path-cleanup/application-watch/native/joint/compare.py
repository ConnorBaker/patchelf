import argparse
import hashlib
import json
import subprocess
from pathlib import Path

p = argparse.ArgumentParser()
for name in ("lean", "sources", "previous", "current", "materialized", "out"):
    p.add_argument(name, type=Path)
a = p.parse_args()
for name, value in vars(a).items():
    setattr(a, name, value.resolve())
a.out.mkdir()
def read(root):
    rows = json.loads((root/"result.json").read_text())
    if isinstance(rows, dict):
        rows = rows["controls"]
    return {(r["kind"],r["case"]):r for r in rows}
def digest(data):
    return hashlib.sha256(data).hexdigest()
old, new, joint = map(read, (a.previous,a.current,a.materialized))
assert old.keys() == new.keys()
roster, records, keys = [], [], []
for key,r in joint.items():
    k,case = key
    src = a.sources/(k+".so")
    qs = r["watches"]
    rec = dict(kind=k,case=case,watches=qs,request=r["request"],source=digest(src.read_bytes()),source_qualification=r["rc"],source_error=r["stderr"])
    records.append(rec)
    files = {"source":src}
    for tag,root,rows,field in [("old",a.previous,old,"edited"),("new",a.current,new,"edited"),("qualified",a.materialized,joint,"output")]:
        row = rows.get(key)
        if row is None:
            continue
        lane = rec[tag] = dict(rc=row["rc"],stderr=row["stderr"].strip())
        if row["rc"]:
            assert row["destination_unchanged"]
            lane["destination_unchanged"]=True
            continue
        f=root/(k+"-"+case+".so")
        data=f.read_bytes()
        outcome=row[field]
        assert digest(data)==outcome["sha256"]
        files[tag]=f
        lane.update(sha256=digest(data),size=len(data),printed=bytes.fromhex(outcome["printed_hex"]).decode().rstrip("\n"),nix=outcome["found"],native=outcome["native"])
    if key in new:
        ro,rn=old[key],new[key]
        rec["same_public_record"]=ro==rn
        if "new" in files and "old" in files:
            rec["identical_public_bytes"]=files["old"].read_bytes()==files["new"].read_bytes()
        if "new" in files and "qualified" in files:
            rec["identical_qualified_public_bytes"]=files["new"].read_bytes()==files["qualified"].read_bytes()
    for tag,f in files.items():
        if case=="unmapped":
            continue
        keys.append((rec,tag,f))
        roster.append("\t".join([str(f)]+[f"{v},{n}" for v,n in qs]))
roster_file=a.out/"origins-input.tsv"
roster_file.write_text("\n".join(roster)+"\n")
proc=subprocess.run([a.lean.resolve(),"--run",Path(__file__).with_name("Physical.lean"),roster_file],check=True,capture_output=True,text=True)
assert len(proc.stdout.splitlines())==len(keys)
for (rec,tag,f),line in zip(keys,proc.stdout.splitlines(),strict=True):
    path,answers=line.split("\t")
    assert str(f)==path
    data=f.read_bytes()
    side=rec.setdefault("origins",{}).setdefault(tag,{})
    for ans in answers.split("|"):
        page,spec=ans.split(":")
        spans=[list(map(int,s.split(","))) for s in spec.split(";") if s]
        assert len(spans)==len(rec["watches"])
        side[page]=[dict(va=va,file_pos=pos,width=count,bytes=data[pos:pos+count].hex()) for (va,n),(pos,count) in zip(rec["watches"],spans,strict=True)]
        assert all(count==n and pos+count<=len(data) for (_,n),(pos,count) in zip(rec["watches"],spans,strict=True))
    assert sorted(map(int,side))==[4096,8192,16384,32768,65536]
for rec in records:
    if rec["case"]=="unmapped": continue
    origins=rec["origins"]
    rec["same_physical_origins_and_requested_bytes"]={k:v==origins["source"] for k,v in origins.items() if k!="source"}
branch_file=a.out/"branches-input.tsv"
branch_rows=[r for r in records if r["case"] != "absent-text"]
branch_file.write_text("".join("\t".join([r["kind"]+"/"+r["case"],str(a.sources/(r["kind"]+".so")),r["request"]]+[f"{v},{n}" for v,n in r["watches"]])+"\n" for r in branch_rows))
branches=subprocess.run([a.lean,"--run",Path(__file__).with_name("Branches.lean"),branch_file],check=True,capture_output=True,text=True)
for rec,line in zip(branch_rows,branches.stdout.splitlines(),strict=True):
    key,branch=line.split("\t")
    assert key==rec["kind"]+"/"+rec["case"]
    rec["chooser_branch"]=branch
(a.out/"report.json").write_text(json.dumps(records,indent=2)+"\n")
