"""Check one original relocation-selected version across an ordinary fitting/moving ELF edit."""
import argparse
import ctypes
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
dynamic = runpy.run_path(str(HERE.parents[2]/"check-soname-suffix.py"))["dynamic"]
REQUEST = "$ORIGIN/../lib"
VERSYM = 0x6ffffff0


def sha(data):
    return hashlib.sha256(data).hexdigest()


def loads(data):
    off, = struct.unpack_from("<Q", data, 32)
    step, count = struct.unpack_from("<HH", data, 54)
    rows = (struct.unpack_from("<II6Q", data, off+i*step) for i in range(count))
    return [p for p in rows if p[0] == 1]


def observe(path):
    data = path.read_bytes()
    row, name, _ = dynamic(data)
    layers = loads(data)
    assert all(p[5] == p[6] and p[2]%4096 == p[3]%4096 for p in layers)

    def read(va, size):
        # These DSOs have no zero-fill tail. Last file-page mapping wins.
        out = bytearray()
        for a in range(va, va+size):
            p = [p for p in layers if p[3]//4096 <= a//4096 < (p[3]+p[5]+4095)//4096][-1]
            assert p[1] & 4
            out.append(data[p[2]+a-p[3]])
        return bytes(out)

    assert row(2)[1] == 24 and row(20)[1] == 7
    _, info, _ = struct.unpack("<QQq", read(row(23)[1],24))
    ordinal, kind = divmod(info, 1<<32)
    assert kind == 1026 and ordinal == 1 and row(11)[1] == 24
    index, = struct.unpack("<I",read(row(6)[1]+24*ordinal,4))
    assert read(row(5)[1]+index,7) == b"getpid\0" and name(1) == "libc.so.6"
    addr = row(VERSYM)[1]+2*ordinal
    value = int.from_bytes(read(addr,2),"little")
    result = dict(sha=sha(data), path=name(15), pool=row(5)[1], versym=row(VERSYM)[1],
                  ordinal=ordinal, halfword=value)
    if platform.system()=="Linux" and platform.machine()=="aarch64" and os.sysconf("SC_PAGE_SIZE")==4096 and platform.libc_ver()[0]=="glibc":
        p=subprocess.run([sys.executable,"-IS",__file__,"--load",str(path.resolve()),str(addr)],
                         capture_output=True,text=True,check=True)
        result["process"]=json.loads(p.stdout)
        assert result["process"] == [42,value]
    return result


def load(path, addr):
    dso=ctypes.CDLL(path, mode=os.RTLD_NOW|os.RTLD_LOCAL)
    fn=ctypes.CDLL(None).dlinfo
    fn.argtypes=[ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
    linkmap=ctypes.POINTER(ctypes.c_size_t)()
    assert fn(dso._handle,2,ctypes.byref(linkmap))==0
    print(json.dumps([dso.probe(),ctypes.c_uint16.from_address(linkmap[0]+addr).value]))


def checks(stage, editors):
    plain=gzip.decompress((HERE/"plain.so.gz").read_bytes())
    assert sha(plain) == "11b46f7d7fce2c167ddaeb0a953d20da9992ceb6a9781a36e2c023e9e1809e41"
    row,_,pool=dynamic(plain)
    first,second=loads(plain)
    limit=first[3]+first[5]
    assert limit==first[2]+first[5]==740 and limit+100<second[2]
    moved=bytearray(plain)
    struct.pack_into("<Q",moved,row(VERSYM)[2],limit)
    assert sha(moved)=="41318a83edf6a3e8983dc79c6a2a3f5f1d8b79feb89582d13639454b0eece27d"
    rights=bytes(moved[limit:limit+4])
    payload=moved[pool:pool+row(10)[1]]+REQUEST.encode()+b"\0"
    assert moved[limit:limit+4+len(payload)] == bytes(4+len(payload))
    values=[]
    for disp in range(5):
        reserved=bytearray(rights+bytes(len(payload)));reserved[disp:disp+len(payload)]=payload
        values.append(int.from_bytes(reserved[2:4],"little"))
    assert [i for i,v in enumerate(values) if v==0]==[3,4]
    result=dict(proposedHalfwords=values)
    for label,data in (("original",plain),("slack",moved)):
        src=stage/(label+".so");src.write_bytes(data)
        rows=result[label]={"input":observe(src)}
        for who,editor in editors.items():
            out=stage/(label+"."+who+".so");out.write_bytes(b"SENTINEL");out.chmod(0o640)
            p=subprocess.run([editor,"--force-rpath","--set-rpath",REQUEST,"--output",out,src],
                             capture_output=True,text=True)
            assert src.read_bytes()==data
            rr=rows[who]=dict(status=p.returncode,stdout=p.stdout,stderr=p.stderr)
            if who=="previous" and label=="slack":
                assert p.returncode==1 and out.read_bytes()==b"SENTINEL" and out.stat().st_mode&0o777==0o640
                continue
            assert p.returncode==0,rr
            obs=rr["output"]=observe(out)
            assert obs["path"]==REQUEST
            if who!="upstream" or label=="original":
                assert obs["halfword"]==rows["input"]["halfword"]
    return result


if __name__=="__main__":
    if sys.argv[1:2]==["--load"]:
        load(sys.argv[2],int(sys.argv[3]))
    else:
        ap=argparse.ArgumentParser(description=__doc__)
        ap.add_argument("candidate",type=Path,help="ordinary editor required to publish both original and slack")
        ap.add_argument("output",type=Path)
        ap.add_argument("--previous",type=Path,help="optional selected 74a baseline")
        ap.add_argument("--upstream",type=Path,help="optional pinned upstream comparison")
        a=ap.parse_args()
        editors={w:str(getattr(a,w).resolve()) for w in ("previous","upstream","candidate") if getattr(a,w)}
        with tempfile.TemporaryDirectory() as d:
            results=checks(Path(d),editors)
        a.output.write_text(json.dumps(results,indent=2)+"\n")
