"""Rebuild the changed command proof from pinned sources and a normal product/Cli tier."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
base = here.parents[2]
parser = argparse.ArgumentParser(description=__doc__)
for arg in ("repo","tier","sdk"):
    parser.add_argument("--"+arg,type=Path,required=True)
parser.add_argument("--audit-built",type=Path,nargs="+",help="Exact project/research artifact tiers for a verified warm replay")
opt = parser.parse_args()
sdk,repo,tier=opt.sdk.resolve(),opt.repo.resolve(),opt.tier.resolve()
tiers = [p.resolve() for p in (opt.audit_built or [])]
rows = json.loads(gzip.decompress((here/"original-ledger.gz").read_bytes()))
routes = json.loads((base/"sources.json").read_text())
older="0db05c0a9"
product="4f4160d102aedd37d83cdfce8a12b9947b376e76"
prefix="research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/"
def blob(pin, path):
    return subprocess.check_output(["git","-C",repo,"show",f"{pin}:{path}"])
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def archived(pin,path):
    return tarfile.open(fileobj=io.BytesIO(blob(pin,path)))
def source_fixtures(root):
    with archived("7cbfc816fe0e4441d53f39149a01c780f62cddaf",prefix+"independent/versym-inputs.tar.gz") as kit:
        original=kit.extractfile("one").read()
    assert hashlib.sha256(original).hexdigest()=="654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
    names = [line.split(":")[0] for line in (here/"original-cases.log").read_text().splitlines()]
    for name in names:
        x=bytearray(original.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0"))
        if name in ("busy","allbusy","hold4"): struct.pack_into("<I",x,0x4064,31)
        if name in ("allbusy","hold4"): struct.pack_into("<I",x,0x4054,8)
        if name=="hold4": struct.pack_into("<I",x,0x4044,42)
        if name=="dynbusy": struct.pack_into("<I",x,0x1c4,29)
        if name=="linux": x[7]=3
        if name=="both-b.section":
            sh,=struct.unpack_from("<I",x,32)
            struct.pack_into("<I",x,sh+40+12,0x8001)
        if name.startswith("width"): struct.pack_into("<I",x,0x6f88,int(name[5:]))
        (root/name).write_bytes(x)
    return ",".join(names)

with tempfile.TemporaryDirectory(prefix="joint-command-") as tmp:
    work=Path(tmp).resolve()
    env=dict(os.environ,LEAN_PATH=str(work),PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    archive=prefix+"production/mapped-objects/qualified/projected-pools/one-key/publication/protected-writes/complete-one-key/sources.tar.gz"
    with archived(older,archive) as old:
        for mod,route in routes.items():
            if route=="tier": continue
            file=Path(*mod.split(".")).with_suffix(".lean")
            dst=work/file
            dst.parent.mkdir(parents=True,exist_ok=True)
            if route in ("archive","patch"): data=old.extractfile(str(file)).read()
            elif route=="local": data=(base/"source"/file).read_bytes()
            else: data=blob(older,route)
            dst.write_bytes(data)
    for patch in [base/"archive.patch",base/"c326/publication.patch"]:
        subprocess.run(["patch","-s","-p1","-i",str(patch)],cwd=work,check=True)
    visited=set()
    def build(name):
        if name in visited: return
        row=rows[name]
        for dep,expected in row["deps"].items():
            assert rows[dep]["artifact"]==expected,(name,dep)
            build(dep)
        file=Path(*name.split(".")).with_suffix(".lean")
        src=work/file
        src.parent.mkdir(parents=True,exist_ok=True)
        if not src.is_file():
            for directory in (here, here.parent, here.parents[1]):
                if (directory/file).is_file():
                    shutil.copyfile(directory/file,src)
                    break
            else:
                if name.startswith("Patchelf."): src.write_bytes(blob(product,"lean/"+str(file)))
                else: shutil.copyfile(tier/file,src)
        assert digest(src)==row["source"],name
        project=name.startswith(("Patchelf.","Cli.")) or name=="Cli"
        for d in [*tiers,*([tier] if project else [])]:
            f=d/file
            if f.is_file() and digest(f)==row["source"] and f.with_suffix(".olean").is_file() and digest(f.with_suffix(".olean"))==row["artifact"]:
                for ext in (".olean",".olean.private",".olean.server",".ir"):
                    facet=f.with_suffix(ext)
                    if facet.is_file():
                        if name == "OriginalCommand": shutil.copyfile(facet,src.with_suffix(ext))
                        else: src.with_suffix(ext).symlink_to(facet.resolve())
                break
        if not src.with_suffix(".olean").exists():
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o",file.with_suffix(".olean"),file],cwd=work,env=env,check=True)
        assert digest(src.with_suffix(".olean"))==row["artifact"],name
        deps=subprocess.check_output([sdk/"lean","--deps",file],cwd=work,env=env,text=True)
        actual={".".join(Path(i).relative_to(work).with_suffix("").parts) for i in deps.splitlines() if Path(i).is_relative_to(work)}
        assert actual==set(row["deps"]),(name,actual,row["deps"])
        visited.add(name)
    build("OriginalCommand")
    assert visited==set(rows)
    subprocess.run([sdk/"leanchecker","OriginalCommand"],cwd=work,env=env,check=True)
    shutil.copyfile(here/"OriginalCases.lean",work/"OriginalCases.lean")
    env["CASES"]=source_fixtures(work)
    actual=subprocess.check_output([sdk/"lean","-DwarningAsError=true","OriginalCases.lean"],cwd=work,env=env,text=True)
    assert actual==(here/"original-cases.log").read_text(),actual
    print(actual,end="")
    print(len(rows),"modules,",sum(len(r["deps"]) for r in rows.values()),"verified direct bindings")
