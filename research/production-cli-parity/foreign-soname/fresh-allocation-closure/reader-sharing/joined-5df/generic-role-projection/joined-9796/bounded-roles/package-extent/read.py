#!/usr/bin/env python3
"""Strict ELF64LE AArch64 two-role C-string demands; never invoke an ELF binary."""
import argparse,hashlib,json,struct
from pathlib import Path
sha=lambda b:hashlib.sha256(b).hexdigest()
canonical=lambda x:json.dumps(x,separators=(',',':'),sort_keys=True).encode()
def inspect(path):
 b=path.read_bytes();assert b[:6]==b'\x7fELF\x02\x01','not ELF64LE'
 def within(off,n):assert 0<=off<=len(b) and 0<=n<=len(b)-off,('file bounds',off,n,len(b))
 def u(fmt,p):within(p,struct.calcsize('<'+fmt));return struct.unpack_from('<'+fmt,b,p)
 assert u('H',18)[0]==183,'not AArch64'
 ph,sh=u('QQ',32);pe,pn,se,sn=u('HHHH',54);assert pe==56 and se==64
 within(ph,pe*pn);within(sh,se*sn)
 phs=[dict(zip(('kind','flags','off','va','pa','fs','ms','align'),u('IIQQQQQQ',ph+i*pe))) for i in range(pn)]
 ss=[dict(zip(('name','kind','flags','va','off','size','link','info','align','entsize'),u('IIQQQQIIQQ',sh+i*se))) for i in range(sn)]
 for p in phs:within(p['off'],p['fs'])
 for s in ss:
  if s['kind']!=8:within(s['off'],s['size'])
 def one(xs,label):assert len(xs)==1,(label,len(xs));return xs[0]
 def backing(va,n):
  hits=[p['off']+va-p['va'] for p in phs if p['kind']==1 and p['va']<=va and va+n<=p['va']+p['fs']]
  off=one(hits,('unique LOAD',va,n));within(off,n);return off
 p=one([p for p in phs if p['kind']==2],'PT_DYNAMIC')
 d=one([s for s in ss if s['kind']==6 and s['va']==p['va'] and s['off']==p['off']],'linked DYNAMIC')
 assert d['link']<len(ss);pool=ss[d['link']];assert pool['kind']==3
 def rows(off,size):
  within(off,size);assert size%16==0
  out=[]
  for i in range(size//16):
   tag,val=u('QQ',off+i*16)
   if tag==0:return out
   out.append((tag,val))
  raise ValueError('unterminated DYNAMIC')
 rt=rows(backing(p['va'],p['fs']),p['fs']);st=rows(d['off'],d['size'])
 def tag(rs,t):return one([v for k,v in rs if k==t],('unique tag',t))
 runtime_pool=(backing(tag(rt,5),tag(rt,10)),tag(rt,10))
 sym=one([s for s in ss if s['kind']==11 and s['va']==tag(rt,6)],'runtime DYNSYM owner')
 assert sym['link']==d['link'] and sym['entsize']==tag(rt,11)==24 and sym['size']%24==0
 assert backing(sym['va'],sym['size'])==sym['off']
 kinds=['NEEDED','RPATH','RUNPATH','version-file','Vernaux','symbol-name']
 demands=[];no_name=[];values={r:{k:[] for k in kinds} for r in ['linked','runtime']}
 def need(role,kind,ordinal,index,pos,size,origin):
  within(pos,size)
  end=b.find(b'\0',pos+index,pos+size) if index<size else -1
  diagnostic=b.find(b'\0',pos+index) if pos+index<len(b) else -1
  value=b[pos+index:end].hex() if end>=0 else None
  demands.append(dict(role=role,kind=kind,ordinal=ordinal,index=index,pool_offset=pos,pool_size=size,origin=origin,ok=end>=0,end_exclusive=(end-pos+1 if end>=0 else None),diagnostic_end_exclusive=(diagnostic-pos+1 if diagnostic>=0 else None),bytes_hex=value))
  values[role][kind].append({'some':value} if end>=0 else {'error':'out-of-bounds-or-unterminated'})
 for role,rs,(pos,size) in [('linked',st,(pool['off'],pool['size'])),('runtime',rt,runtime_pool)]:
  for i,(t,v) in enumerate(rs):
   if t in (1,15,29):need(role,{1:'NEEDED',15:'RPATH',29:'RUNPATH'}[t],i,v,pos,size,'DYNAMIC')
  for i in range(sym['size']//24):
   n=u('I',sym['off']+i*24)[0]
   if n==0:
    no_name.append(dict(role=role,ordinal=i));values[role]['symbol-name'].append({'NoName':True})
   else:need(role,'symbol-name',i,n,pos,size,'DYNSYM')
  if role=='linked':
   candidates=[s for s in ss if s['kind']==0x6ffffffe]
   if not candidates:continue
   vs=one(candidates,'linked VERNEED');assert vs['link']<len(ss)
   vpool=ss[vs['link']];assert vpool['kind']==3
   root=vs['off'];vpos,vsize=vpool['off'],vpool['size'];count=vs['info']
   def read_record(coordinate):
    assert root<=coordinate and coordinate+16<=root+vs['size'],('linked VERNEED bounds',coordinate)
    return coordinate
  else:
   if not any(t==0x6ffffffe for t,v in rs):continue
   root=tag(rs,0x6ffffffe);vpos,vsize=pos,size;count=tag(rs,0x6fffffff)
   def read_record(coordinate):return backing(coordinate,16)
  current=root;seen=set()
  for vi in range(count):
   assert current not in seen,'VERNEED cycle';seen.add(current)
   version,cnt,file,aux,nxt=u('HHIII',read_record(current))
   need(role,'version-file',vi,file,vpos,vsize,'VERNEED')
   ac=current+aux;auxseen=set()
   for ai in range(cnt):
    assert ac not in auxseen,'Vernaux cycle';auxseen.add(ac)
    hv,flags,other,name,anext=u('IHHII',read_record(ac))
    need(role,'Vernaux',f'{vi}:{ai}',name,vpos,vsize,'VERNEED')
    if ai+1<cnt:assert anext>0;ac+=anext
   if vi+1<count:assert nxt>0;current+=nxt
  if count:assert nxt==0,'last counted VERNEED has continuation'
 summary={}
 for role in ['linked','runtime']:
  summary[role]={}
  for kind in kinds:
   xs=[x for x in demands if x['role']==role and x['kind']==kind]
   summary[role][kind]=dict(count=len(xs),max_exclusive_end=max((x['end_exclusive'] or x['diagnostic_end_exclusive'] or 0 for x in xs),default=0),out_of_bounds=[x for x in xs if not x['ok']],ordered_value_sha256=sha(canonical(values[role][kind])))
  summary[role]['NoName_count']=sum(x['role']==role for x in no_name)
 return dict(path=str(path),source_sha256=sha(b),file_size=len(b),linked_pool=[pool['off'],pool['size']],runtime_pool=list(runtime_pool),summary=summary,ordered_demands_sha256=sha(canonical(demands)),ordered_values_sha256={r:sha(canonical(v)) for r,v in values.items()},ordered_values=values,demands=demands,no_name=no_name)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);p.add_argument('inputs',nargs='+',type=Path);a=p.parse_args()
 result=[inspect(f) for f in a.inputs];a.out.write_text(json.dumps(result,indent=2)+'\n')
 for x in result:print(x['path'],x['source_sha256'],json.dumps(x['ordered_values_sha256']),x['ordered_demands_sha256'])
