"""Replay the shared encoder on GNU AArch64 delivery files. Write all files under output."""
import argparse
import hashlib
import json
import os
import resource
import signal
import struct
import subprocess
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
for k in ('fixture','cached-cases','writer','lean','imports','output'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
root,previous,writer,lean,imports,out=(x.resolve() for x in (a.fixture,a.cached_cases,a.writer,a.lean,a.imports,a.output))
out.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
env=os.environ | {'LEAN_PATH':str(imports)+':'+os.environ['LEAN_PATH']}
def run(argv, world=None, expected=0):
    proc=subprocess.run(list(map(str,argv)),cwd=out,env=(env if world is None else env|{'LD_BIND_NOW':'1','LD_LIBRARY_PATH':str(root/world)}),capture_output=True)
    if proc.returncode!=expected: raise RuntimeError((argv,proc.returncode,proc.stdout,proc.stderr))
    return (proc.stdout+proc.stderr).decode()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(name,b):
    path=out/name;path.write_bytes(b);path.chmod(0o755);return path
def tables(b):
    h=struct.unpack_from('<16sHHIQQQIHHHHHH',b)
    ph=[struct.unpack_from('<IIQQQQQQ',b,h[5]+i*56) for i in range(h[10])]
    sh=[struct.unpack_from('<IIQQQQIIQQ',b,h[6]+i*64) for i in range(h[12])]
    names=b[sh[h[13]][4]:]
    return h,ph,sh,[names[s[0]:].split(b'\0',1)[0].decode() for s in sh]
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
base=(previous/'strip-spaced').read_bytes()
h,ph,sh,names=tables(base)
j=0x300
assert h[5]+len(ph)*56<=j and base[j:j+4]==bytes(4)
assert all(s[1] in (0,8) or not (s[4]<j+4 and j<s[4]+s[5]) for s in sh)
assert any(q[0]==1 and q[1]&1 and q[2]==q[3] and q[2]<=j and j+4<=q[2]+q[5] for q in ph)
b=bytearray(base)
assert (h[4]-j)%4==0 and 0 <= h[4]-j < 2**27
struct.pack_into('<I',b,j,0x14000000|((h[4]-j)//4));struct.pack_into('<Q',b,24,j)
entry=write('mapped-entry',b)
b[j:j+4]=bytes(4)
empty=write('mapped-entry-empty',b)
run([empty],'original',-signal.SIGILL)
same=run([lean,'--run',here/'Encoded.lean','--same-parsed',entry,empty]).strip()
assert same=='all parsed input fields equal'
# One externally elected static section symbol uses its linked extended index.
b=bytearray(base); old=names.index('.comment'); sym=names.index('.symtab'); owner=names.index('.strtab')
ordinal=56;row=sh[sym];count=row[5]//24;assert ordinal<count
cell=row[4]+ordinal*24;assert b[cell+4]&15==3
b+=bytes((-len(b))%4);pos=len(b);payload=bytearray(count*4)
struct.pack_into('<I',payload,4*ordinal,owner);b+=payload
struct.pack_into('<IIQQQQIIQQ',b,h[6]+64*old,sh[old][0],18,0,0,pos,len(payload),sym,0,4,4)
struct.pack_into('<H',b,cell+6,65535);struct.pack_into('<Q',b,cell+8,0)
xindex=write('extended-index',b)
trailer=write('true-trailer',(root/'cached').read_bytes()+b'package trailer data\n')
cases=[]
for name,src,exitcode in [('canonical',root/'cached',0),('spaced',previous/'strip-spaced',0),('stripped',previous/'strip-all',0),('header-alias',previous/'aliased-note',0),('pool-alias',previous/'aliased-pool',0),('trailer',trailer,0),('entry',entry,-signal.SIGILL),('xindex',xindex,0)]:
    if not os.access(src,os.X_OK): src=write(name+'.source',src.read_bytes())
    run([src],'original')
    dst=out/(name+'.encoded')
    lines=run([lean,'--run',here/'Encoded.lean',src,dst]).splitlines();dst.chmod(0o755)
    run([dst],'suffix',exitcode)
    row={'case':name,'source':sha(src),'encoded':sha(dst),'native':int(exitcode),'observed':lines}
    if name=='entry':
        sparse=out/'entry.sparse';run([writer,'--replace-needed','libalpha.so','alpha.so','--output',sparse,src])
        run([sparse],'suffix')
        row['input_pair']=[same,0,-int(signal.SIGILL)]
        row['entry_bytes']=[p.read_bytes()[j:j+4].hex() for p in (src,sparse,dst)]
        assert row['entry_bytes']==['70040014','70040014','00000000']
    if name=='xindex':
        sparse=out/'xindex.sentinel';sparse.write_bytes(b'held')
        row['public']=run([writer,'--replace-needed','libalpha.so','alpha.so','--output',sparse,src],expected=1).strip()
        assert 'extended symbol section-index transport' in row['public'] and sparse.read_bytes()==b'held'
        observed=[]
        for file in (src,dst):
            data=file.read_bytes();_,_,rows,labels=tables(data)
            ext=next(s for s in rows if s[1]==18)
            symrow=rows[ext[6]]
            assert struct.unpack_from('<H',data,symrow[4]+24*ordinal+6)[0]==65535
            index=struct.unpack_from('<I',data,ext[4]+4*ordinal)[0]
            observed.append((index,labels[index]))
        assert observed==[(owner,'.strtab'),(owner,'.shstrtab')]
        row['extended_owner']=observed
    cases.append(row)
(out/'receipt.json').write_text(json.dumps(cases,indent=2)+'\n')
