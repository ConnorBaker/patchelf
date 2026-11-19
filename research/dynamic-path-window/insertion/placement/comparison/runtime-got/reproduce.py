#!/usr/bin/env python3
"""Fresh two-leaf reader replay and three source-derived controls; never execute ELF."""
import argparse, hashlib, json, os, pathlib, struct, subprocess
p=argparse.ArgumentParser();p.add_argument('--input',required=True,type=pathlib.Path);p.add_argument('--imports',required=True,type=pathlib.Path);p.add_argument('--lake',required=True,type=pathlib.Path);p.add_argument('--mathlib',required=True,type=pathlib.Path);p.add_argument('--out',required=True,type=pathlib.Path);a=p.parse_args()
root=pathlib.Path(__file__).resolve().parent;a.out.mkdir(parents=True,exist_ok=False);imports=a.out/'imports';imports.mkdir();sha=lambda b:hashlib.sha256(b).hexdigest()
env=dict(os.environ,LEAN_PATH=str(imports.resolve())+':'+str(a.imports.resolve()))
for k in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH']:env.pop(k,None)
records=[]
def run(label,args,expect_exit=0,expected=None):
 cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','-R',str(root/'sources'),*map(str,args)]
 r=subprocess.run(cmd,cwd=a.mathlib,env=env,capture_output=True,text=True)
 (a.out/(label+'.stdout')).write_text(r.stdout);(a.out/(label+'.stderr')).write_text(r.stderr)
 assert r.returncode==expect_exit,(label,r.returncode,r.stdout,r.stderr)
 if expected is not None:assert expected in r.stdout+r.stderr,(label,r.stdout,r.stderr)
 records.append({'label':label,'command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr})
 return r
for name in ['RuntimeGOT','RuntimeGOTMain']:
 r=run('compile-'+name,['-o',imports/(name+'.olean'),root/'sources'/(name+'.lean')]);assert not r.stdout and not r.stderr
source=a.input.resolve();b=bytearray(source.read_bytes());assert b[:6]==b'\x7fELF\x02\x01';phoff=struct.unpack_from('<Q',b,32)[0];n=struct.unpack_from('<H',b,56)[0];assert struct.unpack_from('<H',b,54)[0]==56
ps=[struct.unpack_from('<IIQQQQQQ',b,phoff+56*i) for i in range(n)];dyn=[q for q in ps if q[0]==2];assert len(dyn)==1;off=dyn[0][2];assert off+dyn[0][5]<=len(b);rows=[]
for i in range(dyn[0][5]//16):
 t,v=struct.unpack_from('<QQ',b,off+16*i)
 if not t:break
 rows.append((off+16*i,t,v))
got=[r for r in rows if r[1]==3];assert len(got)==1
run('original',['--run',root/'sources/RuntimeGOTMain.lean',source],expected='pltgot=some')
cases={};data=b.copy();struct.pack_into('<Q',data,got[0][0],0x70000003);cases['absent']=(data,0,'pltgot=none')
data=b.copy();other=next(r for r in rows if r[1]!=3);struct.pack_into('<Q',data,other[0],3);cases['duplicate']=(data,1,'uncaught exception: ambiguous runtime dynamic selector')
data=b.copy();struct.pack_into('<Q',data,got[0][0]+8,2**63);cases['unmapped']=(data,1,'uncaught exception: virtual range has no unique file-backed LOAD mapping')
fixtures=[]
for label,(data,code,message) in cases.items():
 fixture=a.out/(label+'.elf');fixture.write_bytes(data);run(label,['--run',root/'sources/RuntimeGOTMain.lean',fixture.resolve()],code,message);fixtures.append({'label':label,'sha256':sha(data)})
report={'input':str(source),'input_sha256':sha(b),'relevant_environment':{'LEAN_PATH':env['LEAN_PATH']},'sources':{n:sha((root/'sources'/(n+'.lean')).read_bytes()) for n in ['RuntimeGOT','RuntimeGOTMain']},'cwd':str(a.mathlib.resolve()),'fixtures':fixtures,'runs':records,'scope':'actual file-reader replay only; fresh2leaves over caller supplied consistent imports; no ELF execution'}
(a.out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(a.out/'report.json')
