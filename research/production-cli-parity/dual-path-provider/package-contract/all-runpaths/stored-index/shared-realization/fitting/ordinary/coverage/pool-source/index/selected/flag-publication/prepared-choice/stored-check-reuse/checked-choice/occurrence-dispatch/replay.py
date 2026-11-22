"""Replay dispatch equivalence against 78a's authenticated interfaces, then compile the two 599b3 product modules and upper clients."""
from pathlib import Path
import argparse
import difflib
import gzip
import hashlib
import json
import os
import runpy
import shutil
import struct
import sys
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("sdk", type=Path, help="Lean 4.29.1 bin")
p.add_argument("project", type=Path, help="78a product .lake/build/lib/lean")
p.add_argument("cli", type=Path, help="78a Cli library")
p.add_argument("--native599", type=Path, help="Rebind all upper proofs to the source-authenticated 599 native project library")
p.add_argument("--reuse-role-law", action="store_true", help="Rebuild the corrected eight comparison modules using the existing PathRoleRequest law and exit")
args = p.parse_args()
sdk, base, cli = (x.resolve() for x in (args.sdk, args.project, args.cli))
here = Path(__file__).resolve().parent
anchor = here.parent
ordinary = next(p for p in here.parents if p.name == "ordinary")
repo = next(p for p in here.parents if (p / "research/current-plan.json").exists())
old = "78a56f80301d39715282834baaebac57cf3c99fb"
new = "599b3eb9f277862141b622ebf01ae853291d749c"
sha = lambda b: hashlib.sha256(b).hexdigest()
native_evidence = (anchor / "normal-native-78a56f803/main.json.gz").read_bytes()
assert sha(native_evidence) == "50ec72b7c34eb063bc841e2c02244d76fb6e7e2176e7ec77dbfa3d106857f6e0"
ledger = json.loads(gzip.decompress(native_evidence))
assert ledger["source"] == old and sha((sdk / "lean").read_bytes()) == ledger["sdk"]["lean"]
def blob(rev, path):
    return subprocess.check_output(["git", "show", rev + ":" + path], cwd=repo)
def run(args, cwd, paths, **kwargs):
    env = dict(os.environ, PATH=str(sdk)+":"+os.environ["PATH"], LEAN_PATH=":".join(map(str, paths)))
    return subprocess.run(args, check=True, cwd=cwd, env=env, **kwargs)
flags = ["-DwarningAsError=true", "-DmaxHeartbeats=200000"]
with tempfile.TemporaryDirectory(prefix="occurrence-dispatch-") as tmp:
    t = Path(tmp)
    upper, product = t/"upper", t/"product"
    upper.mkdir(); product.mkdir()
    for name,mod in ledger["modules"].items():
        rel = Path(*name.split("."))
        root = cli if name.startswith("Cli.") else base
        for ext, digest in mod["facets"].items():
            f = (root / rel).with_suffix(ext)
            assert sha(f.read_bytes()) == digest, f
            if not name.startswith("Cli.") and name not in {"Patchelf.CLI.Flags","Patchelf.Main"}:
                dest = (product / rel).with_suffix(ext)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.symlink_to(f)
    src = "lean/Patchelf/CLI/Flags.lean"
    before, after = (blob(r,src).decode() for r in (old,new))
    patch = "".join(difflib.unified_diff(before.splitlines(True),after.splitlines(True),
                                         fromfile="a/"+src,tofile="b/"+src))
    assert patch == (here/"dispatch.patch").read_text()
    def excerpt(start, stop):
        return after[after.index(start):after.index(stop)]
    trial = ("import Patchelf.CLI.Flags\nnamespace Patchelf.CLI\nopen Elf\n"
             + excerpt("def storedMode?","def ordinaryPathInput").replace("def storedMode?","def earlyStored?")
             + excerpt("def preferredPathOutput","/-- Project the path setter").replace("def preferredPathOutput","def earlyPreferred").replace("storedMode?", "earlyStored?")
             + "end Patchelf.CLI\n")
    (t/"Trial.lean").write_text(trial)
    if args.reuse_role_law:
        # The normal cone omits this proof module. Extend a disposable view of the authenticated original.
        reference = t/"role-library"
        for name, mod in ledger["modules"].items():
            if name.startswith("Cli."):
                continue
            stem = Path(*name.split("."))
            for ext in mod["facets"]:
                out = (reference/stem).with_suffix(ext)
                out.parent.mkdir(parents=True,exist_ok=True)
                out.symlink_to((base/stem).with_suffix(ext))
        role = "Patchelf/Elf/PathRoleRequest"
        (reference/(role+".lean")).write_bytes(blob(old,"lean/"+role+".lean"))
        run([sdk/"lean",*flags,"-o",role+".olean",role+".lean"], reference,[cli,reference])
        base = reference
    proofs = ["Trial","Every","Lengths","Grows","Obstruction","Cardinal","Identity","Public"]
    for name in proofs:
        if name != "Trial":
            directory = here/"prior-art" if args.reuse_role_law and name == "Lengths" else here
            shutil.copy(directory/(name+".lean"), t)
        run([sdk/"lean", *flags, "-o", name+".olean", name+".lean"], t, [t,cli,base])
    run([sdk/"leanchecker","Public"],t,[t,cli,base])
    run([sdk/"leanchecker","Identity"],t,[t,cli,base])
    if args.reuse_role_law:
        run([sdk/"leanchecker","Patchelf.Elf.PathRoleRequest"],base,[cli,base])
        audit = (here/"LawAudit.lean").read_text()
        audit = "import Patchelf.Elf.PathRoleRequest\n" + audit.replace("let modules := #[","let modules := #[`Patchelf.Elf.PathRoleRequest,")
        (t/"RoleAudit.lean").write_text(audit)
        run([sdk/"lean",*flags,t/"RoleAudit.lean"],t,[t,cli,base])
        raise SystemExit(0)
    run([sdk/"lean", *flags, here/"LawAudit.lean"],t,[t,cli,base])
    (t/"version").write_bytes(blob(new,"version"))
    for mod in ["Patchelf/CLI/Flags","Patchelf/Main"]:
        (product/(mod+".lean")).write_bytes(blob(new,"lean/"+mod+".lean"))
        run([sdk/"lean", *flags, "-o",mod+".olean",mod+".lean"],product,[cli,product])
    if args.native599:
        new_receipt = (here/"normal-native-599b3eb9/main.json.gz").read_bytes()
        assert sha(new_receipt) == "23ac274eadb6ff2e786cba375a5f885733ec1b8f97ec3a07718d0be889bbbeaa"
        complete = json.loads(gzip.decompress(new_receipt))
        assert complete["source"] == new
        product = args.native599.resolve()
        for name, mod in complete["modules"].items():
            root = cli if name.startswith("Cli.") else product
            for ext, digest in mod["facets"].items():
                assert sha((root/Path(*name.split("."))).with_suffix(ext).read_bytes()) == digest
    runpy.run_path(str(anchor.parent.parent/"contract-domain/stored-restore/replay.py"))["stage"](upper)
    upperHashes = json.loads((here/"results.json").read_text())["upperClients"]
    for patchFile, stage in [(anchor/"clients/api.patch","old"),(here/"clients.patch","new")]:
        subprocess.run(["patch","-s","-p1","-i",patchFile],cwd=upper,check=True)
        for name, record in upperHashes.items():
            assert sha((upper/(name+".lean")).read_bytes()) == record[stage]

    order = ["StoredEvidence","StoredPolicy","PublicationProjection","DataRoles","TrailerTransport","RestoreStored","StoredOriginal","StoredFile","CleanupSource","GrowingLayout","SourceLayout","FirstCandidate"]
    for name in order:
        run([sdk/"lean", *flags,"-o",name+".olean",name+".lean"],upper,[upper,cli,product])
    for name in ["StoredEvidence","StoredPolicy","StoredFile","StoredOriginal","FirstCandidate"]:
        run([sdk/"leanchecker",name],upper,[upper,cli,product])
    previous = (anchor/"Owned.lean").read_text()
    start = previous.index("  let modules :=")
    end = previous.index("  let roots :=", start)
    sources = "  let modules := #[" + ",".join("`"+n for n in order) + "]\n"
    (upper/"UpperAudit.lean").write_text(previous[:start] + sources + previous[end:])
    run([sdk/"lean",*flags,upper/"UpperAudit.lean"],upper,[upper,cli,product])
    if args.native599:
        bound = t/"native-clients.json.gz"
        run([sys.executable,here/"native_clients.py",sdk,product,cli,upper,bound],upper,[upper,cli,product])
        actual = json.loads(gzip.decompress(bound.read_bytes()))
        archived = json.loads(gzip.decompress((here/"native-clients.json.gz").read_bytes()))
        assert actual == archived
    fixtures = ordinary/"coverage/pool-one-write/native-69805713e/fixtures"
    dup = gzip.decompress((fixtures/"dup.gz").read_bytes())
    controls = runpy.run_path(str(anchor.parent.parent.parent/"replay.py"))
    z = controls["with_os"](controls["zero_comment"](gzip.decompress((fixtures/"zstd.gz").read_bytes())),43,1)
    (t/"dup").write_bytes(dup); (t/"src").write_bytes(z)
    (t/"counted").write_bytes(b"$ORIGIN/.\0tail")
    data = bytearray(dup)
    shoff = struct.unpack_from("<Q",data,40)[0]
    ent,num = struct.unpack_from("<HH",data,58)
    d = next(i for i in range(num) if struct.unpack_from("<I",data,shoff+i*ent+4)[0] == 6)
    off,n = struct.unpack_from("<QQ",data,shoff+d*ent+24)
    pathRows = [i for i in range(off,off+n,16) if struct.unpack_from("<Q",data,i)[0] in (15,29)]
    assert len(pathRows) == 2 and d != 24
    struct.pack_into("<Q",data,pathRows[0]+8,1)
    struct.pack_into("<Q",data,pathRows[1],29)
    (t/"mix").write_bytes(data)
    data[shoff+24*ent:shoff+25*ent] = data[shoff+d*ent:shoff+(d+1)*ent]
    (t/"ambiguous").write_bytes(data)
    (t/"Command.lean").write_text("import Patchelf.CLI.Flags\ndef main (args : List String) : IO UInt32 := Patchelf.CLI.runFlags args\n")
    expected = json.loads((here/"results.json").read_text())["commands"]
    for name,file,force,request in [("equal","dup",True,"$ORIGIN/."),("changed","dup",True,"ab"),("single","src",True,"$ORIGIN/../lib"),("mixed","mix",False,"ab"),("alias","ambiguous",False,"ab"),("counted","dup",False,None)]:
        for tier in (base,product):
            out = t/"destination"
            out.unlink(missing_ok=True)
            cmd = ([t/"Command.lean", *(["--force-rpath"] if force else []), "--set-rpath", request, "--output",out, t/file]
                   if request is not None else [here/"Counts.lean",t/file,t/"counted",out])
            try:
                result = run([sdk/"lean","--run",*cmd], t, [cli,tier],capture_output=True,text=True)
            except subprocess.CalledProcessError as e:
                result = e
            obs = [result.returncode,sha(out.read_bytes()) if out.exists() else None,result.stderr]
            assert obs == expected[name], (name,obs,expected[name])
    run([sdk/"lean","--run",here/"Source.lean","mix","ambiguous"],t,[cli,base])
    for file,raw,mode in [("dup","$ORIGIN/.","force"),("src","$ORIGIN/../lib","force"),("dup","counted","run")]:
        run([sdk/"lean","--run",here/"Bench.lean",file,raw,mode],t,[t,cli,base])
    for text in ["$ORIGIN/.","ab"]:
        run([sdk/"lean","--run",here/"FirstFacts.lean",t/"dup",text],upper,[upper,cli,product])
