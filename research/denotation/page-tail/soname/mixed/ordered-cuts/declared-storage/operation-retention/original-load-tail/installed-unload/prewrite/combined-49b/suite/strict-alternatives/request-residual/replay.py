"""Exercise sharing before and after SONAME in the ordinary mixed flag command."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent.parent / "60-cli-path-occurrences.elf.gz"

def layout(b):
    start, = struct.unpack_from("<Q",b,40)
    width,n = struct.unpack_from("<HH",b,58)
    hs = [struct.unpack_from("<IIQQQQIIQQ",b,start+i*width) for i in range(n)]
    dyn = next(h for h in hs if h[1]==6)
    pool = hs[dyn[6]]
    return dyn[4],dyn[5],b[pool[4]:pool[4]+pool[5]]

def rows(b):
    pos,size,pool = layout(b)
    rs = []
    for p in range(pos,pos+size,16):
        tag,v = struct.unpack_from("<QQ",b,p)
        if not tag:break
        if tag in (1,14,15,29):
            rs.append((tag,pool[v:pool.index(0,v)].decode(),v,p))
    return rs

def run(editor,d):
    original = gzip.decompress(SOURCE.read_bytes())
    assert hashlib.sha256(original).hexdigest()=="7e9764b96cdba6c885592022f1f7fa4ff1be5cbcca557de9bcfb8a93dcc9fd20"
    source = bytearray(original)
    sn = next(x for x in rows(source) if x[0]==14)
    path = next(x for x in rows(source) if x[0]==29)
    struct.pack_into("<Q",source,sn[3]+8,path[2])
    result={}
    variants=[("plain",original),("alias",source)]
    double=bytearray(original)
    assert double[753:767]==b"__gmon_start__"
    double[753:767]=b"/selected-long"
    for label,ix in [("distinct",1),("shared",path[2]),("distinct_suffix",2),("shared_suffix",path[2]+1)]:
        b=bytearray(double)
        struct.pack_into("<Q",b,sn[3]+8,ix)
        variants.append((label,b))
    for name,b in variants:
        f=d/name; f.write_bytes(b)
        result[name]={"original":rows(b)}
        def cmd(key,opts,file):
            out=d/(name+key);out.write_bytes(b"SENT");before=file.read_bytes()
            p=subprocess.run([editor,*opts,"--output",out,file],capture_output=True)
            assert before==file.read_bytes()
            rec={"rc":p.returncode,"stdout":p.stdout.decode(),"stderr":p.stderr.decode().replace(str(d),"$TMP")}
            if p.returncode:assert out.read_bytes()==b"SENT"
            else:
                z=out.read_bytes()
                off,size,_=layout(z)
                physical=list(struct.iter_unpack("<QQ",z[off:off+size]))
                active=physical[:next(i for i,r in enumerate(physical) if r[0]==0)]
                rec.update(rows=rows(z), policy=[r for r in active if r[0] in (21,0x6ffffffb)],sha=hashlib.sha256(z).hexdigest())
            result[name][key]=rec
            return out if not p.returncode else None
        patharg=["--set-rpath","/s"]
        soname=["--set-soname","changed"]
        cmd("path",patharg,f)
        mid=cmd("soname",soname,f)
        if mid:cmd("staged",patharg,mid)
        cmd("mixed",soname+patharg,f)
        cmd("later",soname+patharg+["--add-debug-tag","--no-default-lib"],f)
        cmd("printed",["--print-soname","--print-rpath",*patharg,*soname],f)
    return result

if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("editor",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        print(json.dumps(run(args.editor.resolve(),Path(d)),indent=2))
