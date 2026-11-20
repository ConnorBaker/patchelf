"""Reopen emitted symbol owners using original tables, without constructor metadata."""
import argparse,hashlib,json,pathlib,struct
from construct import tables
p=argparse.ArgumentParser();p.add_argument('report',type=pathlib.Path);p.add_argument('out',type=pathlib.Path);a=p.parse_args();r=json.loads(a.report.read_text());checked=[]
for case in r['cases']:
 src=pathlib.Path(case['source']).read_bytes();dst=pathlib.Path(case['constructed']['file']).read_bytes()
 assert hashlib.sha256(src).hexdigest()==case['sourceSha256']
 assert hashlib.sha256(dst).hexdigest()==case['constructed']['sha256']
 _,_,_,ss=tables(src);_,_,_,ts=tables(dst)
 pi=next(s for s in ss if s[1]==6)[6];old,new=ss[pi],ts[pi];owners=[]
 for ti,t in enumerate(ss):
  if t[1] not in (2,11):continue
  for i in range(t[5]//24):
   at=t[4]+24*i;s=struct.unpack_from('<IBBHQQ',src,at);d=struct.unpack_from('<IBBHQQ',dst,at)
   if s[3]==pi:
    assert d[:4]==s[:4] and d[5]==s[5] and d[4]-new[3]==s[4]-old[3]
    owners.append(dict(table=ti,ordinal=i,type=s[1]%16,owner=s[3],oldValue=s[4],newValue=d[4],relative=s[4]-old[3]))
   else:assert d==s
 assert owners==[dict(table=9,ordinal=3,type=3,owner=3,oldValue=416,newValue=504,relative=0)]
 checked.append(dict(family=case['family'],request=case['label'],mode=case['mode'],targetSha256=case['constructed']['sha256'],owners=owners))
a.out.write_text(json.dumps(checked,indent=2)+'\n');print('PASS24 original-owned symbol bindings transported; all other symbol records identical')
