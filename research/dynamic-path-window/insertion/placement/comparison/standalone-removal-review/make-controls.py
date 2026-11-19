#!/usr/bin/env python3
"""Build four file-reader controls from the immutable provider fixture."""
import argparse,hashlib,json,pathlib,struct
p=argparse.ArgumentParser();p.add_argument('--provider',required=True,type=pathlib.Path);p.add_argument('--out',required=True,type=pathlib.Path);a=p.parse_args()
b=a.provider.read_bytes();assert hashlib.sha256(b).hexdigest()=='1a9f0336d7406660fd2eb5709cfaf80e893dff058ced8b074a60c5620b8f1a9b';a.out.mkdir(parents=True,exist_ok=False)
ph=struct.unpack_from('<Q',b,32)[0];pn=struct.unpack_from('<H',b,56)[0];ps=[struct.unpack_from('<IIQQQQQQ',b,ph+56*i)for i in range(pn)];ds=[p for p in ps if p[0]==2];assert len(ds)==1;dyn=ds[0];rows=[]
for off in range(dyn[2],dyn[2]+dyn[5],16):
 t,v=struct.unpack_from('<QQ',b,off)
 if t==0:break
 rows.append((off,t,v))
last=rows[-1];assert last[1]==15
cases={'provider':b};q=bytearray(b);debug=next(r for r in rows if r[1]==21);struct.pack_into('<QQ',q,debug[0],15,last[2]);cases['duplicate-path']=q
slot=next(r for r in rows if r[1]==3)
for name,delta in [('got-alias-tag',0),('got-alias-value',8)]:
 q=bytearray(b);struct.pack_into('<Q',q,slot[0]+8,dyn[3]+last[0]+delta-dyn[2]);cases[name]=q
report={}
for name,data in cases.items():
 (a.out/(name+'.elf')).write_bytes(data);report[name]={'sha256':hashlib.sha256(data).hexdigest(),'changed_bytes':sum(x!=y for x,y in zip(b,data))}
assert a.provider.read_bytes()==b
(a.out/'inputs.json').write_text(json.dumps(report,indent=2)+'\n')
