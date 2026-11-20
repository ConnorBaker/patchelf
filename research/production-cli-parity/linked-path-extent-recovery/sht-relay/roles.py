"""Independent ELF64 little-endian inspection of exact file-backed declarations."""
import hashlib,json,struct,sys
from pathlib import Path
def observe(b):
 u=lambda fmt,off:struct.unpack_from('<'+fmt,b,off)
 phoff,shoff=u('QQ',32);phentsz,phnum,shentsz,shnum,shstr=u('HHHHH',54)
 P=[u('IIQQQQQQ',phoff+i*phentsz) for i in range(phnum)]
 S=[u('IIQQQQIIQQ',shoff+i*shentsz) for i in range(shnum)]
 def name(raw,i):
  q=raw.find(b'\x00',i)
  return raw[i:q].hex() if 0<=i<len(raw) and q>=0 else None
 def mapped(va,n):
  offsets=[x[2]+va-x[3] for x in P if x[0]==1 and x[3]<=va and va+n<=x[3]+x[5]]
  return offsets[0] if len(offsets)==1 else None
 def rows(off,extent):
  rs=[]
  for i in range(off,off+extent-15,16):
   t,x=u('QQ',i)
   if t==0:return rs
   rs.append((t,x))
  return rs
 def sec(s):return b[s[4]:s[4]+s[5]]
 def tagged(rs,raw):return [(t,name(raw,i)) for t,i in rs if t in (1,14,15,29)]
 names=sec(S[shstr]); decoys=[s for s in S if name(names,s[0])==b'.dynstr'.hex()]
 ret={'section':[],'program':[]}
 for s in S:
  if s[1]!=6:continue
  rs=rows(s[4],s[5]);ret['section'].append({'extent':s[5],'link':s[6],'linked':tagged(rs,sec(S[s[6]])),'named':[tagged(rs,sec(d)) for d in decoys]})
 for p in P:
  if p[0]!=2:continue
  rs=rows(p[2],p[5]);m=dict(rs);off=mapped(m[5],m[10]);pool=b[off:off+m[10]] if off is not None else b''
  sym=[]
  for s in S:
   if s[1]==11 and s[3]==m.get(6):
    so=mapped(s[3],s[5]);sym.append([name(pool,u('I',so+i)[0]) for i in range(0,s[5],24)] if so is not None else None)
  ret['program'].append({'extent':p[5],'strsz':m[10],'refs':tagged(rs,pool),'symNames':sym})
 return ret
if __name__=='__main__':
 folder=Path(sys.argv[1]);data={}
 for d in sorted(folder.iterdir()):
  if d.is_dir() and (d/'in').is_file():data[d.name]={f.name:observe(f.read_bytes()) for f in d.iterdir() if f.is_file()}
 (folder/'roles.json').write_text(json.dumps(data,indent=2)+'\n')
