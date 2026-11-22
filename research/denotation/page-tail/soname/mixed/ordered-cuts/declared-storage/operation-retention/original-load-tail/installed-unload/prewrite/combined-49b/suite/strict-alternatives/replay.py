"""Replay four source-bound, ordinary VM layout alternatives without an editor AOT build."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
ledger = json.loads(gzip.decompress((here.parents[1]/"main.json.gz").read_bytes()))
version = ledger["source"]
rows = json.loads((here.parent/"first-failures.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
for key in ["product", "sdk", "flat", "old-editor"]:
    parser.add_argument("--"+key, type=Path, required=True)
parser.add_argument("--direct", action="store_true")
parser.add_argument("--extent-room", action="store_true")
parser.add_argument("--later-resources", action="store_true")
args = parser.parse_args()
if args.later_resources: args.extent_room = True
if args.extent_room: args.direct = True
repo, sdk, flat, old = (p.resolve() for p in [args.product,args.sdk,args.flat,args.old_editor])
sha = lambda b: hashlib.sha256(b).hexdigest()
changed = {"Patchelf/CLI/Flags","Patchelf/Main"}

if args.later_resources: changed.add("Patchelf/Elf/InitialLoadTail")

def git(path):
    return sp.check_output(["git","-C",repo,"show",version+":"+path])

def alias_header(b):
    data = bytearray(b)
    base, = struct.unpack_from("<Q",data,32)
    count, = struct.unpack_from("<H",data,56)
    row = next(i for i in range(base,base+56*count,56) if struct.unpack_from("<I",data,i)[0]==0x6474e550)
    struct.pack_into("<II6Q",data,row,0x60012345,4,40,40,40,8,8,1)
    return data

with tempfile.TemporaryDirectory(prefix="e3-strict-suite-") as tmp:
    w=Path(tmp)
    layer=w/"lean"
    for rel,digest in ledger["files"].items():
        key=rel.split("lib/lean/")[-1]
        if key.split(".")[0] in changed:
            continue
        src=flat/key
        assert sha(src.read_bytes())==digest, key
        dest=layer/key
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists(): dest.symlink_to(src)
        if dest.suffix==".olean" and src.with_suffix(".olean.private").exists():
            dest.with_suffix(".olean.private").symlink_to(src.with_suffix(".olean.private"))
    for module in changed:
        src=layer/(module+".lean")
        src.parent.mkdir(parents=True,exist_ok=True)
        src.write_bytes(git("lean/"+module+".lean"))
    (w/"version").write_bytes(git("version"))
    env=dict(os.environ,LEAN_PATH=str(layer))
    sp.run(["patch","-p1","-i",here/("direct-layout.patch" if args.direct else "suite-layout.patch")],cwd=w,check=True)
    if args.extent_room:
        sp.run(["patch","-p1","-i",here/"extent-room.patch"],cwd=w,check=True)
    order = ["Patchelf/CLI/Flags","Patchelf/Main"]
    if args.later_resources:
        sp.run(["patch","-p1","-i",here/"later-resources.patch"],cwd=w,check=True)
        order.insert(0,"Patchelf/Elf/InitialLoadTail")
    for module in order:
        sp.run([sdk/"lean","-DwarningAsError=true","-o",module+".olean",module+".lean"],cwd=layer,env=env,check=True)
    if args.later_resources:
        changes = json.loads((here/"later-results.json").read_text())["changed_bindings"]
        for module in order:
            name = module.replace("/",".")
            for suffix,digest in changes[name]["facets"].items():
                assert sha((layer/(module+suffix)).read_bytes()) == digest, (module,suffix)
            actual = sp.check_output([sdk/"lean","--deps",module+".lean"],cwd=layer,env=env,text=True).splitlines()
            direct = [".".join(Path(f).relative_to(layer).with_suffix("").parts) for f in actual if Path(f).is_relative_to(layer)]
            assert direct == changes[name]["direct"], (module,direct)
            sp.run([sdk/"leanchecker",name],cwd=layer,env=env,check=True)
    (w/"MainOnly.lean").write_text("import Patchelf.Main\n")
    for name,rec in rows.items():
        case=w/"first"/name
        case.mkdir(parents=True)
        (case/"record.json").write_text(json.dumps(rec))
        src=case/"source"
        src.write_bytes(gzip.decompress((here.parent/(name+".elf.gz")).read_bytes()))
        assert sha(src.read_bytes())==rec["source"]
        flags=rec["argv"][:-3]
        for command,dest in [([old],"output"),([sdk/"lean","--run",w/"MainOnly.lean"],"both")]:
            sp.run([*command,*flags,"--output",case/dest,src],env=env,cwd=w,check=True)
        assert sha((case/"output").read_bytes())==rec["selected"]["sha"] and sha(src.read_bytes())==rec["source"]
    names=["first/"+n for n in rows]
    old_read=sp.check_output([sdk/"lean","--run",here/"Reads.lean",*names],cwd=w,env=env,text=True)
    assert old_read==(here/"original-reads.txt").read_text()
    check=(here/"Reads.lean").read_text().replace('dir++"/output"','dir++"/both"')
    (w/"Fresh.lean").write_text(check)
    new_read=sp.check_output([sdk/"lean","--run",w/"Fresh.lean",*names],cwd=w,env=env,text=True)
    assert new_read.count("retain=Except.ok (); place=Except.ok true")==4
    actual=sp.check_output([sys.executable,here/"check-suite.py",repo,old],cwd=w,text=True)
    assert actual==(here/("direct-ordinary.txt" if args.direct else "ordinary.txt")).read_text()
    hdr=w/"header";hdr.mkdir()
    for n in ["source","output"]:
        (hdr/n).write_bytes(alias_header((w/"first/61-cli-program-roles"/n).read_bytes()))
    hcode=(here/"Header.lean").read_text()
    if args.extent_room:
        hcode=hcode.replace("moveSectionDirectory src raw",'moveSectionDirectory src (← IO.ofExcept ((parse src).mapError (fun _ => "parse"))).elf raw')
    (w/"Header.lean").write_text(hcode)
    negative=sp.run([sdk/"lean","--run",w/"Header.lean","header"],cwd=w,env=env,capture_output=True,text=True)
    assert negative.returncode and "opaque payload observes directory move" in negative.stderr
    if args.extent_room:
        sp.run([sys.executable,here/"extent-room.py",repo,sdk/"lean"],cwd=w,env=env,check=True)
    if args.later_resources:
        sp.run([sys.executable,here/"later-scripts.py",repo,sdk,w,old],cwd=w,env=env,check=True)
    print(actual,end="")
    print("Four original refusals explained, four actual command outputs and opaque e_shoff refusal verified.")
