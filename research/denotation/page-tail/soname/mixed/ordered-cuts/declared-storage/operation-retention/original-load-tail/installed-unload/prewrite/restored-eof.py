"""Compare the prewrite forecast to two native consumers after real trailer restoration."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
ORIGINAL = "48ff8f7ab167f30afcb41399fbd9420c33257c37e067d24005e27263ea42a8e8"


def make(k, tail, active_export=False):
    files = json.loads(gzip.decompress((BASE/"gnu-bytes.json.gz").read_bytes()))
    base = base64.b64decode(files[ORIGINAL])
    assert hashlib.sha256(base).hexdigest() == ORIGINAL
    head = bytearray(3264 + len(tail))
    head[:720] = base[:720]
    head[2560:3264] = base[720:1424]
    struct.pack_into("<Q", head, 40, 2560)
    struct.pack_into("<QQ", head, 96, 2176, 2176+k)
    load, = struct.unpack_from("<I",head,360)
    assert load & 0xffc003ff == 0x39400020
    struct.pack_into("<I",head,360,(load & ~(4095<<10)) | ((2176+k-1)<<10))
    if active_export:
        assert struct.unpack_from("<QQ",head,272)==(0x400210,96)
        # Keep an eight-byte declared export at the first active DYNAMIC row.
        struct.pack_into("<QQ",head,272,0x400198,8)
    head[3264:] = tail
    return bytes(head)


def collect(tmp, args):
    assert os.uname().machine == "aarch64" and os.sysconf("SC_PAGE_SIZE")==4096
    native = runpy.run_path(str(BASE/"native-frame.py"))
    product = args.product
    ledger = json.loads(gzip.decompress((HERE/"combined-49b/main.json.gz").read_bytes()))
    for filename, expected in ledger["files"].items():
        assert hashlib.sha256((product/filename).read_bytes()).hexdigest()==expected,filename
    env = dict(os.environ, PATH=str(args.lean.parent)+os.pathsep+os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str,[tmp,product/".lake/build/lib/lean",
                                                   product/".lake/packages/Cli/.lake/build/lib/lean"])))
    for path in [BASE/"LoadTail.lean",BASE/"Point.lean",HERE/"Forecast.lean",HERE/"Pad.lean",HERE/"RestoredWindow.lean"]:
        shutil.copyfile(path,tmp/path.name)
        subprocess.run([args.lean,"-DwarningAsError=true","-o",path.stem+".olean",path.name],
                       cwd=tmp,env=env,check=True,capture_output=True)
    subprocess.run([args.lean.parent/"leanchecker","RestoredWindow"],env=env,cwd=tmp,check=True)
    results = {}
    families = [("nonzero",1,b"5"),("zero",1,b"\0"),("absent",1,b""),
                ("zero-prefix",3,b"\0\x35\x53"),("late-nonzero",8,bytes(8)+b"5"),
                ("short-zero-trailer",8,bytes(3)),("active-export",3,b"\0\x35\x53")]
    for name, k, tail in families:
        case = tmp/name
        case.mkdir()
        original = make(k,tail,name=="active-export")
        src, req, body, out, fixed, shorter = [case/f for f in ("source","soname","body","restored","chosen","shorter")]
        src.write_bytes(original)
        assert original.count(b"libsample.so\0")==1
        req.write_bytes(original.replace(b"libsample.so\0", b"libedited.so\0"))
        observed = subprocess.run([args.lean,"--run",HERE/"RestoredEOF.lean",src,req,body,out,fixed,shorter],
                              env=env,cwd=tmp,capture_output=True,text=True)
        assert observed.returncode == 0, (observed.stdout,observed.stderr)
        lean = observed.stdout.splitlines()
        reports = {}
        for p in [src,body,out,fixed,shorter]:
            p.chmod(0o755)
            linux = native["linux"](p,0x400880,k)
            glibc = native["glibc"](p,0x400880,k)
            exit_code = subprocess.run([p]).returncode
            assert linux[-1] == exit_code and glibc == bytes(k)
            data = p.read_bytes()
            dynamic = subprocess.check_output(["readelf","-dW",p],text=True)
            soname = "libsample.so" if p==src else "libedited.so"
            assert "Library soname: ["+soname+"]" in dynamic
            reports[p.name] = dict(size=len(data),sha256=hashlib.sha256(data).hexdigest(),
                                   linux=linux.hex(),exit=exit_code,glibc=glibc.hex(),soname=soname)
        first = next((i for i,x in enumerate(tail) if x),len(tail))
        gap = max(0,k-first) if first<len(tail) else 0
        last = tail[k-1] if len(tail)>=k else 0
        assert lean[1:] == ["qualifies true",f"gap {gap}","same views/layers/origins true",f"0 0 0 {last} 0",
                            "same views/layers/origins true","0 0 0 0 0"],lean
        for obj, n in [(out,0),(fixed,gap),(shorter,max(0,gap-1))]:
            assert obj.read_bytes() == body.read_bytes() + bytes(n) + tail
        assert all(reports[key]["linux"]==bytes(k).hex() for key in ["source","body","chosen"])
        assert (reports["shorter"]["linux"]==bytes(k).hex()) == (gap==0)
        result = dict(originalSpan=k,trailer=tail.hex(),gap=gap,lean=lean,files=reports)
        if args.candidate and name in ["nonzero","zero-prefix","active-export"]:
            checks = subprocess.run([args.lean,"--run",HERE/"EOFCaller.lean",src,body,out,fixed],
                                    cwd=tmp,env=env,capture_output=True,text=True)
            assert checks.returncode==0,(checks.stdout,checks.stderr)
            result["suppliedChecks"] = checks.stdout.splitlines()
            published = {}
            for proposal in [body,out,fixed]:
                ready = proposal.with_name(proposal.name+".ready")
                if ready.exists():
                    ready.chmod(0o755)
                    data = ready.read_bytes()
                    published[proposal.name] = dict(sha=hashlib.sha256(data).hexdigest(),size=len(data),
                        originalTailPreserved=data.endswith(tail),linux=native["linux"](ready,0x400880,k).hex(),
                        glibc=native["glibc"](ready,0x400880,k).hex(),exit=subprocess.run([ready]).returncode)
            result["actualPreparedFiles"] = published
            normal = {}
            for key, exe in [("upstream",args.upstream),("candidate",args.candidate)]:
                dest = case/(key+"-file")
                dest.write_bytes(b"untouched destination")
                command = subprocess.run([exe,"--set-soname","libedited.so","--output",dest,src],
                                         capture_output=True,text=True)
                item = dict(status=command.returncode,error=command.stderr.strip())
                data = dest.read_bytes()
                if command.returncode:
                    assert data==b"untouched destination"
                else:
                    dest.chmod(0o755)
                    item.update(sha256=hashlib.sha256(data).hexdigest(),size=len(data),
                                originalTailPreserved=data.endswith(tail),exit=subprocess.run([dest]).returncode,
                                linux=native["linux"](dest,0x400880,k).hex(),glibc=native["glibc"](dest,0x400880,k).hex())
                    assert "[libedited.so]" in subprocess.check_output(["readelf","-dW",dest],text=True)
                normal[key] = item
            result["ordinaryCommand"] = normal
        results[name] = result
    return results


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("lean","product"):
        parser.add_argument(arg,type=lambda v:Path(v).resolve())
    parser.add_argument("--candidate",type=lambda s:Path(s).resolve())
    parser.add_argument("--upstream",type=lambda s:Path(s).resolve())
    args=parser.parse_args()
    if args.candidate or args.upstream:
        assert args.candidate and args.upstream
        for path, digest in [(args.candidate,"0643891ecb5debd27a623f38e3878f3bc18a6464dc101f43df263fa10bea692a"),
                             (args.upstream,"48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261")]:
            assert hashlib.sha256(path.read_bytes()).hexdigest()==digest
    with tempfile.TemporaryDirectory(prefix="root-restored-eof-") as d:
        print(json.dumps(collect(Path(d),args),indent=2))
