"""Read both GNU version-name declarations. Preserve their independent string bounds."""
from pathlib import Path
import hashlib,struct,json,sys
def u(b,fmt,i):return struct.unpack_from('<'+fmt,b,i)
def version_views(b):
 phoff,shoff=u(b,'QQ',32);ps,pn,ss,sn,_=u(b,'HHHHH',54)
 p=[u(b,'IIQQQQQQ',phoff+i*ps) for i in range(pn)];s=[u(b,'IIQQQQIIQQ',shoff+i*ss) for i in range(sn)]
 def off(va):return next(a[2]+va-a[3] for a in p if a[0]==1 and a[3]<=va<a[3]+a[5])
 def read(start,n,po,sz):
  result=[]
  def name(i):return ('bad',i) if i>=sz or b.find(0,po+i,po+sz)<0 else b[po+i:b.index(0,po+i,po+sz)].decode()
  for _ in range(n):
   version,count,file,ax,advance=u(b,'HHIII',start);cur=start+ax;entries=[]
   for _ in range(count):
    h,flags,other,idx,nxt=u(b,'IHHII',cur);entries.append((other,flags,h,idx,name(idx)));cur+=nxt
   result.append((version,file,name(file),entries));start+=advance
  return result
 active=next(x for x in p if x[0]==2);rows={}
 for i in range(active[2],active[2]+active[5],16):
  t,v=u(b,'QQ',i)
  if not t:break
  rows[t]=v
 sect=next(x for x in s if x[1]==0x6ffffffe);pool=s[sect[6]]
 return {'runtime':read(off(rows[0x6ffffffe]),rows[0x6fffffff],off(rows[5]),rows[10]),'section':read(sect[4],sect[7],pool[4],pool[5])}
if __name__=='__main__':
 out=Path(sys.argv[1]);out.mkdir(exist_ok=False);src=Path(sys.argv[2]).read_bytes();old=Path(sys.argv[3]).read_bytes();j={}
 sht=u(src,'Q',40)[0];size=sht+64*21+32
 for k,b in [('original',src),('previous',old),('two-fields',bytearray(src))]:
  if k=='two-fields':
   struct.pack_into('<Q',b,64976,29);struct.pack_into('<Q',b,size,528)
   (out/k).write_bytes(b)
  j[k]={'sha':hashlib.sha256(b).hexdigest(),'versions':version_views(b)}
 for label,point in [('covered',size),('adjacent',size-8)]:
  b=bytearray(src);pos=64+56*6;struct.pack_into('<QQQQQ',b,pos+8,point,0,0,8,8)
  (out/label).write_bytes(b);(out/label).chmod(0o755)
 (out/'versions.json').write_text(json.dumps(j,indent=2)+'\n')
 for label,data in j.items():print(label,[(k,sum(not isinstance(x[-1],str) for r in v for x in r[-1])) for k,v in data['versions'].items()])
