"""Reconstruct the selected source closure and compile it, optionally using one verified parent."""
import argparse, functools, gzip, hashlib, json, os, subprocess, sys
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
for n in ("repo","out","lake","mathlib","parent-imports"):
    p.add_argument("--"+n,type=Path,required=n in ("repo","out"))
p.add_argument("--parent",choices=("compact","rehome","common"),default="rehome")
p.add_argument("--prepare-only",action="store_true")
p.add_argument("--overlay",type=Path,help="Source replacements with an unchanged direct import graph.")
p.add_argument("--root",action="append")
a=p.parse_args()
here=Path(__file__).resolve().parent
out=a.out.resolve()
out.mkdir(exist_ok=False,parents=True)
src=out/"source";obj=out/"imports"
src.mkdir();obj.mkdir()
def load(f):
    return json.loads(gzip.decompress((here/f).read_bytes()))
def sha(b):
    return hashlib.sha256(b).hexdigest()
rows=load("sources.json.gz");support=load("changes.json.gz")
overlay=json.loads((a.overlay/"sources.json").read_text()) if a.overlay else {}
assert set(overlay)<=set(rows)
parent=here.parent/"ordinary-source-rehome"
subprocess.run([sys.executable,parent/"build.py","--repo",a.repo.resolve(),"--out",out/"rehome","--prepare-only"],check=True)
seen={}
def build(n):
    if n in seen:
        return
    row=rows[n]
    for d in row["deps"]:build(d)
    f=src/(n+".lean")
    local=here/"sources"/f.name
    if n in overlay: raw=(a.overlay/"sources"/f.name).read_bytes()
    elif local.is_file(): raw=local.read_bytes()
    elif n in support: raw=support[n].encode()
    else:raw=(out/"rehome"/"source"/f.name).read_bytes()
    expected_source=overlay.get(n,row["source"])
    assert sha(raw)==expected_source,n
    f.write_bytes(raw)
    old=row if a.parent=="common" else row.get("parents",{}).get(a.parent)
    pred=a.parent_imports/(n+".olean") if a.parent_imports else None
    reusable=bool(pred and pred.exists() and old and old["source"]==expected_source and
                  sorted(old["deps"])==sorted(row["deps"]) and all(seen[d] for d in row["deps"]) and
                  sha(pred.read_bytes())==old["artifact"])
    seen[n]=reusable
    art=obj/(n+".olean")
    if reusable:art.symlink_to(pred.resolve())
    elif not a.prepare_only:
        if not a.lake or not a.mathlib:p.error("--lake and --mathlib are required for compilation")
        subprocess.run([a.lake.resolve(),"env","lean","-DwarningAsError=true","-DmaxHeartbeats=200000",
                        "-R",src,"-o",art,f],cwd=a.mathlib.resolve(),
                       env=dict(os.environ,LEAN_PATH=str(obj)),check=True)
for n in a.root or ["PackagingAppendMain","OptionalRoleReadMain"]:build(n)
print(json.dumps({"sources":len(seen),"reused":sum(seen.values()),"prepare_only":a.prepare_only}))
