from pathlib import Path
import struct,json,hashlib
def inspect(p):
 b=p.read_bytes();assert b[:6]==b'\x7fELF\x02\x01';assert struct.unpack_from('<H',b,18)[0]==183
 u16=lambda p:struct.unpack_from('<H',b,p)[0];u32=lambda p:struct.unpack_from('<I',b,p)[0];u64=lambda p:struct.unpack_from('<Q',b,p)[0]
 ph=[struct.unpack_from('<IIQQQQQQ',b,u64(32)+i*u16(54)) for i in range(u16(56))];sh=[struct.unpack_from('<IIQQQQIIQQ',b,u64(40)+i*u16(58)) for i in range(u16(60))]
 def mapped(va,n):
  hits=[x[2]+va-x[3] for x in ph if x[0]==1 and x[3]<=va and va+n<=x[3]+x[5]];assert len(hits)==1;return hits[0]
 dyn=next(x for x in ph if x[0]==2);s=next(x for x in sh if x[1]==6 and x[3]==dyn[3] and x[4]==dyn[2]);pool=sh[s[6]]
 rows=[]
 for i in range(min(dyn[5],s[5])//16):
  t,v=struct.unpack_from('<QQ',b,dyn[2]+16*i)
  if not t:break
  rows.append((t,v))
 vals=dict(rows);pos=mapped(vals[5],vals[10]);assert pos==pool[4];cap=min(vals[10],pool[5]);sym=next(x for x in sh if x[1]==11 and x[3]==vals[6]);assert sym[6]==s[6];assert mapped(sym[3],sym[5])==sym[4]
 def name(idx):
  nul=b.index(0,pos+idx);return {'index':idx,'length':nul-pos-idx,'end_inclusive':nul-pos,'within_runtime':nul-pos<vals[10],'within_linked':nul-pos<pool[5],'text':b[pos+idx:nul].decode('utf-8','replace')}
 symbols=[dict(symbol=i,**name(u32(sym[4]+24*i))) for i in range(sym[5]//24) if u32(sym[4]+24*i)]
 versions=[]
 if 0x6ffffffe in vals:
  q=mapped(vals[0x6ffffffe],16)
  for _ in range(vals.get(0x6fffffff,0)):
   version,cnt,file,aux,nxt=struct.unpack_from('<HHIII',b,q);versions.append(dict(role='provider',**name(file)));a=q+aux
   for _ in range(cnt):
    _,_,_,idx,anxt=struct.unpack_from('<IHHII',b,a);versions.append(dict(role='need',**name(idx)))
    if not anxt:break
    a+=anxt
   if not nxt:break
   q+=nxt
 return {'sha256':hashlib.sha256(b).hexdigest(),'DYNAMIC':{'runtime':dyn[5],'linked':s[5],'common_capacity':min(dyn[5],s[5])//16,'live_rows':len(rows)},'pool':{'runtime':vals[10],'linked':pool[5],'offset':pos,'common':cap},'symbols':symbols,'runtime_need_strings':versions,'symbols_all_complete_both':all(x['within_runtime'] and x['within_linked'] for x in symbols),'runtime_need_all_complete_both':all(x['within_runtime'] and x['within_linked'] for x in versions)}
if __name__ == '__main__':
 import argparse
 ap=argparse.ArgumentParser(description='Inspect actual AArch64 ELF64LE declared string supports; no ELF validity certification.')
 ap.add_argument('--out',type=Path,required=True)
 ap.add_argument('files',type=Path,nargs='+')
 a=ap.parse_args()
 x={str(p):inspect(p) for p in a.files}
 a.out.write_text(json.dumps(x,indent=2)+'\n')
