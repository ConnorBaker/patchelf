"""Original-side finite assignment for the two held i386 clients."""
from pathlib import Path
from struct import unpack_from,pack
from matrix import cases,goal,Image
import hashlib,json
D=Path(__file__).parent
def predict(b,args):
 image=Image(b)
 u32=lambda off:unpack_from('<I',b,off)[0]
 def phy(va):
  hits=[o+va-a for k,o,a,_,n,*_ in image.programs if k==1 and a<=va<a+n]
  assert len(hits)==1 and image.mapped(va,1)==b[hits[0]:hits[0]+1]
  return hits[0]
 anchor=u32(phy(0x08001492));active=next(a for k,o,a,*_ in image.programs if k==2)
 sh=[unpack_from('<10I',b,u32(32)+40*i) for i in range(unpack_from('<H',b,48)[0])]
 dyn,=[s for s in sh if s[1]==6]
 dynamic=[('linked',dyn[4],sh[dyn[6]][4]),('compiled',phy(anchor),None),('loaded',phy(active),None)]
 writes={};reads=set(); roles=[]
 for role,pos,pool in dynamic:
  rows=[]; cursor=pos
  while True:
   tag,idx=unpack_from('<II',b,cursor);reads.update(range(cursor,cursor+4))
   if tag==0:break
   if tag!=1:reads.update(range(cursor+4,cursor+8))
   rows.append((cursor,tag,idx));cursor+=8
  if pool is None: pool=phy([i for _,t,i in rows if t==5][-1])
  old=[]
  for loc,t,i in rows:
   if t!=1:continue
   p=pool+i;e=b.index(0,p)
   reads.update(range(p,e+1));old.append((loc+4,i,b[p:e].decode()))
  wanted=goal(args,[s for _,_,s in old])
  kept=rows
  shrink=len(wanted)!=len(old)
  if shrink:
   drops={args[i+1] for i,arg in enumerate(args[:-1]) if arg=="--remove-needed"}
   byloc={loc-4:s for loc,_,s in old}
   kept=[r for r in rows if r[1]!=1 or byloc[r[0]] not in drops]
   erase=range(pos,cursor+8);reads.difference_update(erase)
   payload=bytearray(b"".join(b[a:a+8] for a,_,_ in kept)+b[cursor:cursor+8]+bytes(8*(len(rows)-len(kept))))
  slots=[(pos+8*i+4,idx) for i,(_,tag,idx) in enumerate(kept) if tag==1]
  assert len(slots)==len(wanted)
  keys=[]
  for (loc,prior),name in zip(slots,wanted):
   idx=next(i for _,i,s in old if s==name)
   for j,c in enumerate(pack('<I',idx)):
    if shrink:payload[loc-pos+j]=c
    else:assert writes.setdefault(loc+j,c)==c
   keys.append((loc,prior,idx))
  if shrink:
   for k,c in enumerate(payload,pos):assert writes.setdefault(k,c)==c
  roles.append((role,keys))
 assert all(b[k]==v for k,v in writes.items() if k in reads)
 out=bytearray(b)
 for k,v in writes.items():out[k]=v
 return bytes(out),roles
def main():
 report=[]
 for p in sorted((D/'data').glob('*.2')):
  for key,args in cases:
   expected,roles=predict(p.read_bytes(),args)
   assert expected==(D/'out'/(p.name+'-'+key)).read_bytes()
   report.append(dict(file=p.name,case=key,roles=roles,sha256=hashlib.sha256(expected).hexdigest()))
 (D/'predicted.json').write_text(json.dumps(report,indent=2)+'\n')
 print('Sixteen complete grouped outputs predicted from originals.')
if __name__=='__main__':main()
