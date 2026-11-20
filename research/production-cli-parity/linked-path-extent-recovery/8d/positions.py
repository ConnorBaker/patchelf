"""Test when a tag-only deletion preserves all live nonpath entries."""
import argparse, json, os, struct, subprocess, hashlib
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('source','world','editor','out'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir()
base=bytearray(a.source.read_bytes())
off=struct.unpack_from('<Q',base,64+56*4+8)[0]
sh=struct.unpack_from('<Q',base,40)[0]+64*21
def row(b,i):return struct.unpack_from('<QQ',b,off+16*i)
def put(b,i,r):struct.pack_into('<QQ',b,off+16*i,*r)
def names(b):
    pool=next(v for i in range(33) if (r:=row(b,i))[0]==5 for v in [r[1]])
    out=[]
    for i in range(37):
        tag,ix=row(b,i)
        if not tag:break
        if tag in (1,15,29):
            start=pool+ix;out.append([tag,b[start:b.index(0,start)].decode()])
    return out
def run(cmd):
    r=subprocess.run(cmd,cwd=a.world,capture_output=True,timeout=20,env=dict(PATH=os.defpath,LC_ALL='C'))
    return [r.returncode,r.stdout.decode(errors='replace').strip(),r.stderr.decode(errors='replace').strip()]
def materialize(label,b):
    f=a.out/label;f.write_bytes(b);f.chmod(0o755)
    return f
def obs(f):
    b=f.read_bytes()
    return dict(native=run([f,'--version']),refs=names(b),printed=run([a.editor,'--print-rpath',f]))
assert row(base,0)[0]==1 and row(base,30)[0]==0x6ffffff9 and row(base,31)==(29,1540) and row(base,32)[0]==0
result={}
for case in ('trailing','two-trailing','interposed'):
 b=base.copy()
 if case=='two-trailing':
    put(b,32,(15,1540));struct.pack_into('<Q',b,sh+32,34*16)
 elif case=='interposed':
    needed,rel,path=row(b,0),row(b,30),row(b,31)
    put(b,0,rel);put(b,30,path);put(b,31,needed)
 f=materialize(case,b)
 index=30 if case=='interposed' else 31
 naive=b.copy();put(naive,index,(0,row(naive,index)[1]))
 good=b.copy()
 if case=='interposed':
    put(good,30,row(b,31))
    put(good,31,(0,row(b,31)[1]))
 else:good=naive.copy()
 got=dict(original=obs(f),simple=obs(materialize(case+'-simple',naive)),required=obs(materialize(case+'-required',good)))
 t=a.out/(case+'-normal');t.write_bytes(b'sentinel')
 status=run([a.editor,'--remove-rpath','--output',t,f])
 got['normal']=status
 if status[0]==0:
    t.chmod(0o755);got['actual']=obs(t)
 else:assert t.read_bytes()==b'sentinel'
 got['sourcePayload']=b[off+31*16+8:off+33*16].hex();got['requiredPayload']=good[off+31*16+8:off+33*16].hex()
 result[case]=got
print(json.dumps(result,indent=2))
