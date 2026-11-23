"""Run registered observations through actual normal CLI executables and Debian glibc."""
from pathlib import Path
import argparse
import hashlib
import json
import resource
import runpy
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
s = runpy.run_path(str(HERE.parent / "subscriptions.py"))
fixtures = runpy.run_path(str(HERE.parent / "eof-backing/replay.py"))
extra = runpy.run_path(str(HERE.parent / "reback/replay.py"))
I, P, Elf = s["I"], s["P"], s["E"]
old = b"/lib/ld-linux.so.2"
sha = lambda b: hashlib.sha256(b).hexdigest()


def writable_pool(stock):
    """Put the original live pool on the pre-existing writable LOAD and retain its names."""
    b = bytearray(fixtures["perm"](stock, False))
    e = Elf(b)
    (pos, length), _ = e.strings()
    ph, load = next((a,p) for a,p in e.programs if p[0]==1 and p[6]&2)
    section, _ = e.section(b".dynstr")
    dynamic = e.section(b".dynamic")[1]
    dest = len(b)
    va = load[2]+dest-load[1]
    b.extend(b[pos:pos+length])
    struct.pack_into("<II",b,ph+16,len(b)-load[1],len(b)-load[1])
    struct.pack_into("<II",b,section+12,va,dest)
    for at in range(dynamic[4],dynamic[4]+dynamic[5],8):
        if struct.unpack_from("<I",b,at)[0]==5:
            struct.pack_into("<I",b,at+4,va)
    return bytes(b)


def check(tool, qemu, loader, libc, work):
    def run(cmd):
        return subprocess.run(cmd, capture_output=True, env={"LC_ALL":"C"})
    stock = (s["here"].parents[4] / "tests/no-rpath-prebuild/no-rpath-i386").read_bytes()
    assert sha(stock) == s["api"]["comparators"]["parent"]["SOURCE"]
    guest = work / "guest"
    (guest / "lib").mkdir(parents=True)
    (guest / "foo").mkdir()
    for interp in (I, old):
        shutil.copy2(loader, guest/interp.decode()[1:])
    shutil.copy2(libc, guest/"foo/libc.so.6")

    def observe(path):
        data = path.read_bytes()
        elf = Elf(data)
        interp, rows = elf.interp(), elf.strings()[1]
        names = run([tool, "--print-interpreter", "--print-rpath", "--print-needed", path])
        route = next((n.encode() for t,n in rows if t in [15,29]), b"")
        assert names.returncode == 0 and names.stdout == interp+b"\n"+route+b"\nlibc.so.6\n"
        # Only the final RUNPATH supplies the provider on a real changed compound result.
        pre = ["-E","LD_LIBRARY_PATH=/foo"] if route != P else []
        proc = run([qemu,"-L",guest,*pre,path])
        return dict(sha256=sha(data), size=len(data), phnum=len(elf.programs),
                    phoff=int.from_bytes(data[28:32],"little"), shoff=int.from_bytes(data[32:36],"little"),
                    original_interp_copies=data.count(old), guest=proc.returncode, stdout=proc.stdout.decode(),
                    interp=interp.decode(), runpath_sha=sha(route))

    results = {}
    for label, data in {
        "stock":stock, "three":fixtures["guest_source"](stock), "four":fixtures["guest_source"](stock,True),
        "alias":extra["enrolled_byte"](stock,0x8049058),
        "writable-source":s["enroll"](writable_pool(stock)),
        "write":s["enroll"](fixtures["perm"](stock,False)),
        "mprotect":s["enroll"](fixtures["perm"](stock,True)),
    }.items():
        src,mid,out = (work/x for x in ("original","mid","final"))
        src.write_bytes(data)
        src.chmod(0o755)
        result = {"source":observe(src)}
        midpoint = False
        interp, route = ["--set-interpreter",I], ["--set-rpath",P]
        for name, args, source, dest in [
            ("interpreter",interp,src,mid), ("then-path",route,mid,out), ("compound",interp+route,src,out),
            ("printed",["--print-interpreter"]+interp+route,src,out), ("stored",interp+["--set-rpath","libc.so.6"],src,out),
            ("path",route,src,out),
        ]:
            if source == mid and not midpoint:
                continue
            dest.write_bytes(b"prior")
            dest.chmod(0o755)
            r = run([tool,"--page-size","4096",*args,"--output",dest,source])
            row = dict(status=r.returncode, stdout=r.stdout.decode(), stderr=r.stderr.decode())
            assert r.stdout == (old+b"\n" if name == "printed" else b"")
            if r.returncode:
                assert dest.read_bytes() == b"prior"
            else:
                row["published"] = observe(dest)
                assert row["published"]["interp"] == (old if name == "path" else I).decode()
                expected = {"interpreter":b"", "stored":b"libc.so.6"}.get(name,P)
                assert row["published"]["runpath_sha"] == sha(expected)
                if dest == mid: midpoint = True
            result[name] = row
        assert result["compound"].get("published") == result["printed"].get("published")
        if midpoint: assert result["compound"].get("published") == result["then-path"].get("published")
        results[label] = result
    return {"editor_sha256":sha(tool.read_bytes()), "observations":results}


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("editor","qemu","loader","libc"):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(check(args.editor.resolve(),args.qemu,args.loader,args.libc,Path(temp)),indent=2))
