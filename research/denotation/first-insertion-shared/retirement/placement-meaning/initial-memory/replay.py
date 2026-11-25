"""Measure one GNU-linked object's value at Linux exec and in the original Lean guard."""
import hashlib
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
ORIGINAL_HEADER = "54cdbdaa471a8d563cdd8d8437ae58ba1158579e"
CASES = [
    ("ro53",4,2049,53), ("ro79",4,2049,79), ("rw53",6,2049,53),
    ("rw79",6,2049,79), ("ro-bss-eof",4,2049,None),
    ("ro-backed-eof",4,1,None), ("ro-backed-zero",4,1,0),
    ("ro-backed-53",4,1,53),
]
PAIRS = [
    ("ro53","ro79",True), ("rw53","rw79",True), ("ro53","rw53",True),
    ("ro53","ro-bss-eof",True), ("ro-backed-eof","ro-backed-zero",False),
    ("ro-backed-53","ro-backed-zero",False),
]


def run(args, **kw):
    return subprocess.run(args,check=True,capture_output=True,**kw).stdout


def replay(lean,work):
    assert platform.machine()=="aarch64" and os.sysconf("SC_PAGE_SIZE")==4096
    run(["as","-o",work/"probe.o",ROOT/"research/denotation/page-tail/probe.s"])
    run(["ld","--build-id=none","-T",HERE/"layout.ld","-o",work/"probe",work/"probe.o"])
    binary = (work/"probe").read_bytes()
    assert struct.unpack_from("<H",binary,16)[0]==2
    phoff = struct.unpack_from("<Q",binary,32)[0]
    stride,num = struct.unpack_from("<HH",binary,54)
    assert num==2
    row = phoff+stride
    kind,flags,pos,va,_,filesz,memsz,_ = struct.unpack_from("<II6Q",binary,row)
    assert (kind,flags,va,filesz,memsz)==(1,4,0x420000,1,2049)
    index = pos+0x800
    assert len(binary) < index
    symbol, = (line.strip() for line in run(["readelf","-sW",work/"probe"],text=True).splitlines() if line.endswith(" sampled"))
    assert "0000000000420800" in symbol and "1 OBJECT" in symbol
    cases={}
    for name,access,extent,mark in CASES:
        data=bytearray(binary.ljust(index,b'\0'))
        struct.pack_into("<I",data,row+4,access)
        struct.pack_into("<Q",data,row+40,extent)
        if mark is not None:
            data.append(mark)
        file=work/name
        file.write_bytes(data)
        file.chmod(0o755)
        observed=subprocess.run([file],capture_output=True)
        assert observed.stdout==observed.stderr==b"" and observed.returncode==(0 if access&2 or mark is None else mark)
        cases[name]={"marker":mark,"flags":access,"memsz":extent,"exit":observed.returncode,"sha256":hashlib.sha256(data).hexdigest()}
    (work/"editor/Editor").mkdir(parents=True)
    h=work/"editor/Editor/Header.lean"
    h.write_bytes(run(["git","-C",ROOT,"cat-file","blob",ORIGINAL_HEADER]))
    run(["git","apply",HERE/"initial-v1.patch"],cwd=work)
    hashed=run(["git","hash-object",h],text=True).strip()
    assert hashed.startswith("7cb469f93"), hashed
    env=dict(os.environ,PATH=str(lean.parent)+os.pathsep+os.environ["PATH"],LEAN_PATH=str(work/"editor"))
    run([lean,"-o","Editor/Header.olean","Editor/Header.lean"],cwd=work/"editor",env=env)
    pairs=[]
    for a,b,want in PAIRS:
        answer=run([lean,"--run",HERE/"Read.lean",work/a,work/b],cwd=work/"editor",env=env,text=True).strip()
        assert answer==str(want).lower(),(a,b,answer)
        pairs.append({"source":a,"compared":b,"keepsInitial":want,"same_exit":cases[a]["exit"]==cases[b]["exit"]})
    return {"host":platform.release(),"ubuntu":Path("/proc/version_signature").read_text().strip(),"page":4096,
            "GNU_ld":run(["ld","--version"],text=True).splitlines()[0],"Lean":run([lean,"--version"],text=True).strip(),
            "candidate_header":hashed,"symbol":symbol,"file_origin":index,"cases":cases,"comparisons":pairs}


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-guest-init-") as tmp:
        print(json.dumps(replay(Path(sys.argv[1]).resolve(),Path(tmp)),indent=2))
