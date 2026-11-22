"""Exercise two candidate Nix hash windows that share one mutable ELF byte."""
import argparse
import ctypes
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
WITNESS = json.loads(gzip.decompress((HERE.parent / "verified.json.gz").read_bytes()))
TARGET, = WITNESS["registered"]["last31.so"]["references"]
KEY = Path(TARGET).name[:32].encode()
WANTED = "$ORIGIN/new"
PUBLISH = HERE.parents[1] / "string-origins/Prepare.lean"
CFG = RESEARCH/"production-cli-parity/path-version-needs/fitting-source-choice/mode-source/ordinary-choice/typed-first-9459/final-file/scan.nix"
ASSEMBLY = RESEARCH/"production-cli-parity/runtime-path-stop/compound-rename/callable/export.s"


def sections(data):
    shoff, = struct.unpack_from("<Q",data,40)
    stride, n, index = struct.unpack_from("<HHH",data,58)
    rows = [struct.unpack_from("<IIQQQQIIQQ",data,shoff+stride*i) for i in range(n)]
    start = rows[index][4]
    return {data[start+r[0]:data.index(0,start+r[0])]:r for r in rows}


def observations(path, address, symbol):
    # Each pathname is unique. Read the mapped data and actual live RUNPATH index.
    class LinkMap(ctypes.Structure):
        _fields_ = [("bias",ctypes.c_ulong),("name",ctypes.c_char_p),("ld",ctypes.POINTER(ctypes.c_ulong))]
    d = ctypes.CDLL(str(path))
    info = ctypes.POINTER(LinkMap)()
    assert ctypes.CDLL(None).dlinfo(ctypes.c_void_p(d._handle),2,ctypes.byref(info)) == 0
    m = info.contents
    window = bytes((ctypes.c_uint8*63).from_address(m.bias+address-31))
    tags = {}
    for i in range(64):
        tag = m.ld[i*2]
        if tag == 0:
            break
        tags[tag] = m.ld[i*2+1]
    return window, getattr(d,symbol)(), ctypes.string_at(tags[5]+tags[29]).decode()


def registration(path):
    assert CFG.is_file()
    opts = ["--store","daemon","--eval-store","daemon","--option","sandbox","false",
            "--option","substitute","false",CFG,"--argstr","elf",path]
    out = Path(subprocess.check_output(["nix-build","--no-out-link",*opts],text=True).strip())
    assert out.read_bytes() == path.read_bytes()
    refs = subprocess.check_output(["nix-store","--store","daemon","-q","--references",out],text=True).splitlines()
    return str(out),refs


def run(w, vm, lean):
    assert KEY[0] == 115 and KEY[-1] == 51 and (115 ^ 51) == 64
    mask = 0xbf
    domain = [n for n in range(256) if (n & mask) == (115 & mask)]
    assert domain == [51,115]
    records = {}
    for shifted in (True,False):
        label = "overlap" if shifted else "separated"
        prefix = KEY[:31] if shifted else b"Z"+KEY[1:31]
        symbol = (KEY[1:]+b"-lib/path").decode()
        old = (b"/test/"+prefix+KEY+b"-lib/path").decode()
        src = w/(label+".so")
        asm = w/"input.s"
        asm.write_text(ASSEMBLY.read_text().replace("EXPORT_NAME",'"'+symbol+'"'))
        subprocess.run(["as",asm,"-o",w/"input.o"],check=True)
        subprocess.run(["ld","-s","-shared","--hash-style=gnu","-soname",WANTED,"-rpath",old,
                        w/"input.o","-o",src],check=True)
        data = src.read_bytes()
        assert data.count(KEY)==1
        k = data.index(KEY)
        sec = sections(data)
        pool = sec[b".dynstr"]
        sym = sec[b".dynsym"]
        assert struct.unpack_from("<I",data,sym[4]+sym[9])[0]+pool[4]==k+1
        address = pool[3]+k-pool[4]
        original,call,search = observations(src,address,symbol)
        assert call==42 and search==old and original==prefix+KEY
        dyn=sec[b".dynamic"]
        rows={tag:(pos,index) for pos in range(dyn[4],dyn[4]+dyn[5],dyn[9])
              for tag,index in [struct.unpack_from("<QQ",data,pos)] if tag in (14,29)}
        assert data[pool[4]+rows[14][1]:].startswith(WANTED.encode()+b"\0")
        for n in domain:
            out=bytearray(data)
            struct.pack_into("<Q",out,rows[29][0]+8,rows[14][1])
            out[k]=n
            buf=w/f"{label}-{n}-candidate"
            buf.write_bytes(out)
            dest=w/f"{label}-{n}-published"
            env=os.environ|{"LEAN_PATH":str(vm)}
            subprocess.run([lean,"--run",PUBLISH,src,buf,WANTED,dest],env=env,check=True)
            assert dest.read_bytes()==out
            window,call,search=observations(dest,address,symbol)
            assert window[:31]==original[:31] and window[32:]==original[32:]
            assert (window[31]&mask)==(original[31]&mask) and search==WANTED and call==42
            found=[i for i in range(len(out)-len(KEY)+1) if out.startswith(KEY,i)]
            path,refs=registration(dest)
            assert refs==([TARGET] if found else [])
            assert found==([k] if n==115 else ([k-31] if shifted else []))
            records[f"{label}-{n}"]={"sourceSHA256":hashlib.sha256(data).hexdigest(),"sha256":hashlib.sha256(out).hexdigest(),
                "size":len(out),"changedOperandOffset":k,"originalHashOffsets":[k],"newHashOffsets":found,
                "liveWindow":window.hex(),"mask":mask,"maskedOperand":n&mask,"call":call,"search":search,
                "registered":path,"references":refs}
    return records


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vm",type=Path)
    parser.add_argument("lean",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="nix-hash-window-") as t:
        print(json.dumps(run(Path(t),args.vm.resolve(),args.lean.resolve()),indent=2,sort_keys=True))
