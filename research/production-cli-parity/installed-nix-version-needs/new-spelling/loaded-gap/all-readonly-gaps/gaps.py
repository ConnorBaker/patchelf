"""Enumerate and mark each truly unowned file byte in the first read-only LOAD."""
from pathlib import Path
import struct, json
def spans(data):
 assert data[:6]==b'\x7fELF\x02\x01'
 entry=struct.unpack_from('<HHIQQQIHHHHHH',data,16)
 _,_,_,_,po,so,_,hs,pw,pn,sw,sn,_=entry
 headers=[struct.unpack_from('<II6Q',data,po+pw*i) for i in range(pn)]
 sections=[struct.unpack_from('<II4QII2Q',data,so+sw*i) for i in range(sn)]
 first=next(h for h in headers if h[0]==1 and h[1]==4)
 start,stop=first[2],first[2]+first[5]
 areas=[(0,hs),(po,po+pw*pn),(so,so+sw*sn)]
 areas.extend((h[2],h[2]+h[5]) for h in headers if h[0]!=1 and h[5])
 areas.extend((s[4],s[4]+s[5]) for s in sections if s[1]!=8 and s[5])
 assert all(0<=lo<=hi<=len(data) for lo,hi in areas)
 cur=start;gaps=[]
 for lo,hi in sorted(areas):
  if hi<=start or lo>=stop:continue
  if cur<lo:gaps.append((cur,lo))
  cur=max(cur,min(hi,stop))
 if cur<stop:gaps.append((cur,stop))
 return start,stop,gaps
def generate(src,outdir):
 original=src.read_bytes()
 start,stop,gaps=spans(original)
 changed=bytearray(original)
 for lo,hi in gaps:
  for pos in range(lo,hi): changed[pos]^=1+pos%255
 assert (852,856) in gaps
 (outdir/'marked').write_bytes(changed)
 neighbor=bytearray(changed);neighbor[856]^=1
 (outdir/'neighbor').write_bytes(neighbor)
 return dict(load=[start,stop],gaps=gaps,marked=sum(b-a for a,b in gaps),neighbor=856)
if __name__=='__main__':
 import sys
 print(json.dumps(generate(Path(sys.argv[1]),Path(sys.argv[2]))))
