#!/usr/bin/env python3
import argparse, hashlib, json, os, struct, subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('lean',type=Path);p.add_argument('imports',type=Path);p.add_argument('cli_imports',type=Path);p.add_argument('out',type=Path);a=p.parse_args();a.out.mkdir()
src=a.source.read_bytes();u=lambda d,f,o:struct.unpack_from('<'+f,d,o)
ph,=u(src,'Q',32);sh,=u(src,'Q',40);ps,pn,ss,sn,ns=u(src,'5H',54)
rows=[u(src,'II4QII2Q',sh+i*ss) for i in range(sn)]
names=src[rows[ns][4]:rows[ns][4]+rows[ns][5]]
ni,= [i for i,r in enumerate(rows) if names[r[0]:].split(b'\0',1)[0]==b'.note.nixos.ldcache']
note=rows[ni];pi,=[i for i in range(pn) if u(src,'I',ph+i*ps)[0]==4 and u(src,'Q',ph+i*ps+8)[0]==note[4]]
owner=next(i for i,r in enumerate(rows) if i!=ni and r[2]&0x40 and r[1] not in [4,9])
watch=next(i for i in range(pn) if u(src,'I',ph+i*ps)[0]==0x6474e551)
def edit(changes):
 d=bytearray(src)
 for fmt,off,value in changes:struct.pack_into('<'+fmt,d,off,value)
 return d
cases={'dedicated':(src,True),'edge-info-erased':(edit([('Q',sh+owner*ss+8,rows[owner][2]|0x40),('I',sh+owner*ss+44,ni)]),False),'edge-link-erased':(edit([('Q',sh+owner*ss+8,rows[owner][2]|0x80),('I',sh+owner*ss+40,ni)]),False)}
live=next(i for i,r in enumerate(rows) if r[1]==11)
cases['edge-info-survivor']=(edit([('Q',sh+owner*ss+8,rows[owner][2]|0x40),('I',sh+owner*ss+44,live)]),True)
for name,delta,ok in [('equal-header-overlap',1,True),('changed-header-overlap',0,False)]:
 cases[name]=(edit([('I',ph+watch*ps,0x6ffea000),('Q',ph+watch*ps+8,ph+pi*ps+delta),('Q',ph+watch*ps+32,1),('Q',ph+watch*ps+40,1)]),ok)
sym=next(r for r in rows if r[1]==2)
cases['symbol-edge-erased']=(edit([('H',sym[4]+24+6,ni)]),False)
cases['shared-note']=(edit([('Q',sh+ni*ss+32,note[5]+4),('Q',ph+pi*ps+32,note[5]+4),('Q',ph+pi*ps+40,note[5]+4)]),False)
report=[];env={**os.environ,'LEAN_PATH':str(a.imports)+':'+str(a.cli_imports)}
for name,(data,expected) in cases.items():
 source=a.out/(name+'.so');target=a.out/(name+'-out.so');source.write_bytes(data)
 cmd=[str(a.lean),'--run',str(Path(__file__).with_name('Check.lean')),str(source),str(target)]
 r=subprocess.run(cmd,env=env,capture_output=True,text=True)
 actual=r.returncode==0
 report.append(dict(name=name,expected=expected,accepted=actual,source_sha256=hashlib.sha256(data).hexdigest(),output_sha256=hashlib.sha256(target.read_bytes()).hexdigest() if target.exists() else None,stdout=r.stdout,stderr=r.stderr))
 assert actual==expected,(name,r.returncode,r.stdout,r.stderr)
(a.out/'results.json').write_text(json.dumps(report,indent=2)+'\n');print(f'{len(report)} source/reopened-note controls pass')
