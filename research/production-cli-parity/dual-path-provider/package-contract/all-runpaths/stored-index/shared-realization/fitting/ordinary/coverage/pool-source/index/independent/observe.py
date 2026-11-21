"""Reconstruct the dangling RPATH source independently and read the three files' linked and runtime records."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
def sha(data): return hashlib.sha256(data).hexdigest()
def linked_and_runtime(b):
    assert b[:6]==b"\x7fELF\x02\x01"
    shoff=struct.unpack_from("<Q",b,40)[0]; stride,n=struct.unpack_from("<HH",b,58)
    sh=[struct.unpack_from("<IIQQQQIIQQ",b,shoff+i*stride) for i in range(n)]
    phoff=struct.unpack_from("<Q",b,32)[0]; stride,n=struct.unpack_from("<HH",b,54)
    ph=[struct.unpack_from("<II6Q",b,phoff+i*stride) for i in range(n)]
    def entries(off,size):
        row=[]
        for p in range(off,off+size,16):
            tag,val=struct.unpack_from("<QQ",b,p)
            if tag==0: break
            row.append((tag,val,p+8))
        return row
    def read(rows, off, size):
        [(tag,index,field)]=[r for r in rows if r[0] in (15,29)]
        end=b.find(0,off+index,off+size) if index<size else -1
        return dict(tag=tag,index=index,field=field,poolFileOffset=off,poolBytes=size,
                    spelling=b[off+index:end].decode() if end>=0 else None)
    [dyn]=[s for s in sh if s[1]==6]
    linked=read(entries(dyn[4],dyn[5]),sh[dyn[6]][4],sh[dyn[6]][5])
    [segment]=[p for p in ph if p[0]==2]
    rows=entries(segment[2],segment[5])
    [base]=[v for t,v,_ in rows if t==5]; [size]=[v for t,v,_ in rows if t==10]
    [load]=[p for p in ph if p[0]==1 and p[3]<=base and base+size<=p[3]+p[5]]
    return {"linked":linked,"load":read(rows,load[2]+base-load[3],size)}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for f in ["sdk","upper","lower","zstd","report"]: p.add_argument("--"+f,type=Path,required=True)
    args=p.parse_args();base=args.zstd.read_bytes()
    assert sha(base)=="e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f"
    row=linked_and_runtime(base)["linked"]
    b=bytearray(base);struct.pack_into("<Q",b,row["field"],row["poolBytes"])
    assert sum(x!=y for x,y in zip(b,base,strict=True))==2
    env=os.environ|{"LEAN_PATH":os.pathsep.join(str(p.resolve()) for p in [args.upper,args.lower])}
    cases={}
    with tempfile.TemporaryDirectory(prefix="independent-path-index-") as tmp:
        src,mid,out=[Path(tmp)/n for n in ["original","middle","output"]];src.write_bytes(b)
        cmd=[args.sdk.resolve()/"lean","-DwarningAsError=true","--run",HERE/"Observe.lean",src,mid,out]
        observed=subprocess.check_output(cmd,env=env,cwd=tmp,text=True).strip()
        for f in [src,mid,out]:
            data=f.read_bytes();read=linked_and_runtime(data)
            for role in read.values():
                assert role["index"]==15125 and role["field"]==1045256
                assert role["spelling"]==(None if f==src else "$ORIGIN/../lib")
            cases[f.name]={"sha":sha(data),"records":read}
        assert cases["original"]["sha"]=="ad9708e18a83e1e2f6a1df846ee5ccc76b6676f68699f8c26dd93fc25588cd32"
        assert cases["output"]["sha"]=="c4127cd01cd9d5b1167fabfc7dd5dec3cada18e3b33aaf8dbbd39d3924cc3d28"
    args.report.write_text(json.dumps({"selected":observed,"inputs":cases},indent=2)+"\n")
if __name__=="__main__": main()
