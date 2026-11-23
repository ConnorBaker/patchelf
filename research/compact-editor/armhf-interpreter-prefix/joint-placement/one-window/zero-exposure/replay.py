"""Replay last-LOAD initial bytes against the compact reader and i386 guest."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
BASE = "10298194e63749b5b5d197b87b43b1e38c26295b"
SLICE = "f391f631f58f14e5712b730d3122df5386e6ee32"
TRIAL = ("three-mid", "three-final", "four-mid", "four-final")
API = runpy.run_path(str(HERE.parent / "subscriptions.py"))


def blob(ref, path):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{ref}:{path}"])


def fixtures(work):
    source = blob(BASE, "tests/no-rpath-prebuild/no-rpath-i386")
    three = API["all_three"](source)
    registered = API["enroll"](three)
    read = API["byte_reader"]
    originals = {
        "stock": source, "count": read(source, 0x804802c),
        "shoff-low": read(source, 0x8048020), "shoff-next": read(source, 0x8048021),
        "bss": read(source, 0x8049658), "past-bss": read(source, 0x804965c),
        "three": three, "three-enrolled": registered,
    }
    receipts = json.loads(blob("70cbc579c", (HERE.parent/"subscriptions.json").relative_to(ROOT)))
    shift, path = API["shift"], API["P"]
    for label, src in originals.items():
        for key, data in [("bss-only", shift(src, path, False)), ("page", shift(src, path)), ("padded", shift(src, path, True, True))]:
            assert hashlib.sha256(data).hexdigest() == receipts[label][key]["sha256"]
    four = runpy.run_path(str(HERE.parent/"eof-backing/replay.py"))["guest_source"](source, True)
    (work/"four-source").write_bytes(four)
    (work/"four-narrow").write_bytes(shift(four,path,preserve_offset_byte=True,payload_at=1629))
    narrow = shift(registered, path, preserve_offset_byte=True, payload_at=1629)
    dirty = bytearray(narrow)
    dirty[1624:1628] = registered[1624:1628]
    exposed = bytearray(registered)
    struct.pack_into("<II", exposed, 148+16, 296, 296)
    for label, data in [("original", registered), ("raw-exposure", exposed),
                        ("declared-only", shift(registered, path, preserve_offset_byte=True, payload_at=1628)),
                        ("subscribers", narrow), ("full-page", shift(registered, path, True, True)),
                        ("subscribers-with-dirty-bss", dirty)]:
        (work/label).write_bytes(data)


def replay(args, work):
    fixtures(work)
    if args.registered:
        for label in TRIAL:
            shutil.copyfile(args.registered/label, work/label)
    if args.rw:
        assert hashlib.sha256(args.rw.read_bytes()).hexdigest()=="caf8690a6ab817a6d4fd46b06f5c98eb836f7ee8c7ed4254a8008b4215a2bd24"
        for who,source in [("three","original"),("four","four-source")]:
            for variant,flags in [("mid",[]),("final",["--set-rpath",API["P"]])]:
                subprocess.run([args.rw,"--page-size","4096","--set-interpreter",API["I"],*flags,
                                "--output",work/(who+"-"+variant),work/source],check=True)
    for label in ["original","four-source","four-narrow",*TRIAL]:
        if not (work/label).exists():
            continue
        data=(work/label).read_bytes()
        _,s=API["E"](data).section(b".symtab")
        enrolled=[(i,va,size) for i,(_,va,size,info,_,idx) in enumerate(struct.iter_unpack("<IIIBBH",data[s[4]:s[4]+s[5]]))
                  if info & 15 == 1 and idx==0xfff1]
        expect=[(37,0x804802c,2),(42,0x8048020,1),(44,0x804965c,1)]
        assert enrolled == expect+([(46,0x804865c,1)] if label.startswith("four-") else [])
    (work/"Editor").mkdir()
    (work/"Editor/Header.lean").write_bytes(blob(BASE,"editor/Editor/Header.lean")+(HERE/"backing.lean").read_bytes())
    arm = HERE.parents[2].relative_to(ROOT)
    (work/"Projection.lean").write_bytes(blob(BASE, arm/"projected/Projection.lean").replace(b"import Editor.Interpreter",b"import Editor.Header",1))
    (work/"Installed.lean").write_bytes(blob(SLICE, arm/"joint-placement/eof-pool/Installed.lean"))
    for n in ["Scheduled","Covered","Observe"]:
        shutil.copyfile(HERE/(n+".lean"),work/(n+".lean"))
    env = {**os.environ, "LEAN_PATH":str(work), "PATH":str(args.sdk)+os.pathsep+os.environ["PATH"]}
    lean = [args.sdk/"lean","-DwarningAsError=true","-DmaxHeartbeats=200000"]
    for n in ["Editor/Header","Projection","Installed","Scheduled","Covered"]:
        subprocess.run([*lean,"-o",n+".olean",n+".lean"],cwd=work,env=env,check=True)
    output = subprocess.check_output([*lean,"--run","Observe.lean",str(work)],cwd=work,env=env,text=True)
    reads = (HERE/"reads.txt").read_text().splitlines()
    assert output.splitlines() == (reads if (args.registered or args.rw) else reads[:-4]),output
    print(output,end="",flush=True)
    subprocess.run([args.sdk/"leanchecker","--fresh","Covered"],cwd=work,env=env,check=True)
    subprocess.run([*lean,HERE/"Audit.lean"],cwd=work,env=env,check=True)
    lines = (HERE/"guest.txt").read_text().splitlines()
    if not (args.registered or args.rw):
        lines = lines[:-4]
    if args.qemu:
        guest = work/"root"
        (guest/"lib").mkdir(parents=True)
        (guest/"foo").mkdir()
        for name in ("ld-linux.so.2","ld-linux-aarch64.so.1"):
            shutil.copyfile(args.loader,guest/"lib"/name)
        shutil.copyfile(args.libc, guest/"foo/libc.so.6")
    for line in lines:
        label, sz, digest, values = line.split(" ",3)
        data = (work/label).read_bytes()
        assert len(data)==int(sz) and hashlib.sha256(data).hexdigest()==digest
        if not args.qemu:
            continue
        values = json.loads(values)
        for address,expected in zip([None,*range(0x8049658,0x804965e)],values,strict=True):
            dest = work/"executable"
            dest.write_bytes(data if address is None else API["byte_reader"](data,address))
            dest.chmod(0o755)
            where = ["-E","LD_LIBRARY_PATH=/foo"] if label in ("original","raw-exposure") or label.endswith("-mid") else []
            got = subprocess.run([args.qemu,"-L",guest,*where,dest],capture_output=True)
            assert (got.returncode,got.stdout,got.stderr)==(expected,b"",b""),(label,address,got)
        print(line,flush=True)
    if args.qemu:
        for line in (HERE/"alias.txt").read_text().splitlines():
            label,sz,digest,status,ro,rw = line.split()
            src=work/label
            if not src.exists():
                continue
            data=src.read_bytes()
            assert len(data)==int(sz) and hashlib.sha256(data).hexdigest()==digest
            for address,want in [(None,status),(0x804865c,ro),(0x804965c,rw)]:
                dest=work/"executable"
                dest.write_bytes(data if address is None else API["byte_reader"](data,address))
                env=["-E","LD_LIBRARY_PATH=/foo"] if label=="four-source" else []
                t=subprocess.run([args.qemu,"-L",guest,*env,dest],capture_output=True)
                assert (t.returncode,t.stdout,t.stderr)==(int(want),b"",b""),(label,address,t)
            print(line,flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("sdk",type=Path)
    trial=cli.add_mutually_exclusive_group()
    trial.add_argument("--rw",type=Path,help="frozen ordinary RW trial binary caf8690a")
    trial.add_argument("--registered",type=Path,help="optional directory containing the four frozen ordinary RW trial outputs")
    for opt in ["qemu","loader","libc"]:
        cli.add_argument("--"+opt,type=Path)
    args = cli.parse_args()
    args.sdk = args.sdk.resolve()
    if any((args.qemu,args.loader,args.libc)) and not all((args.qemu,args.loader,args.libc)):
        cli.error("supply all three guest paths together")
    with tempfile.TemporaryDirectory(prefix="zero-exposure-") as temp:
        replay(args,Path(temp))
