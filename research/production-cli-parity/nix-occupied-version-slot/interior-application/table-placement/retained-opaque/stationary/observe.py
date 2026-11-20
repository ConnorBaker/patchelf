import hashlib,struct,subprocess
def sha(b):return hashlib.sha256(b).hexdigest()
def call(a):
 r=subprocess.run(list(map(str,a)),capture_output=True);return dict(exit=r.returncode,stdout=r.stdout.decode(errors='replace'),stderr=r.stderr.decode(errors='replace'))
def elf(b):
 phoff=struct.unpack_from('<Q',b,32)[0];shoff=struct.unpack_from('<Q',b,40)[0];pn=struct.unpack_from('<H',b,56)[0];sn=struct.unpack_from('<H',b,60)[0]
 ps=[struct.unpack_from('<IIQQQQQQ',b,phoff+i*56)for i in range(pn)];ss=[struct.unpack_from('<IIQQQQIIQQ',b,shoff+i*64)for i in range(sn)]
 def at(va,n):
  p=next(p for p in ps if p[0]==1 and p[3]<=va and va+n<=p[3]+p[5]);o=p[2]+va-p[3];assert o+n<=len(b);return b[o:o+n]
 def roles():
  out=[]
  for typ,origin,n,link in [('linked',s[4],s[5],s[6])for s in ss if s[1]==6]+[('runtime',p[2],p[5],None)for p in ps if p[0]==2]:
   rows=[]
   for j in range(n//16):
    t,v=struct.unpack_from('<QQ',b,origin+j*16)
    if not t:break
    rows.append((t,v))
   tags=dict(rows)
   pool=b[ss[link][4]:ss[link][4]+ss[link][5]]if link is not None else at(tags[5],tags[10])
   strings=[(t,pool[v:].split(b'\0',1)[0].hex())for t,v in rows if t in [1,14,15,29,0x7fffffff,0x7ffffffd,0x6ffffefa,0x6ffffefb,0x6ffffefc]]
   syms=[]
   for s in ss:
    if s[1]==11:
     sp=b[ss[s[6]][4]:ss[s[6]][4]+ss[s[6]][5]]
     for j in range(s[5]//24):
      nm,info,other,idx,value,size=struct.unpack_from('<IBBHQQ',b,s[4]+j*24);syms.append((sp[nm:].split(b'\0',1)[0].hex(),info,other,value,size))
   ver=[b[s[4]:s[4]+s[5]].hex() for s in ss if s[1] in [0x6fffffff,0x6ffffffe,0x6ffffffd]]
   out.append(dict(role=typ,strings=strings,symbols=syms,versions=ver))
  return out
 return ps,ss,roles()
def obs(src,out):
 a=src.read_bytes();b=out.read_bytes();ap,ass,ar=elf(a);bp,bss,br=elf(b)
 unknown=lambda ps,bs:[dict(header=list(p),payload=bs[p[2]:p[2]+p[5]].hex())for p in ps if p[0]==0x600000fb]
 without=lambda rs:[dict(r,strings=[x for x in r['strings']if x[0]not in [15,29]])for r in rs]
 pools=[]
 for s in bss:
  if s[1]==3 and s[2]&2:
   pools.append([s[3],s[5],[p[1]for p in bp if p[0]==1 and p[3]<=s[3]and s[3]+s[5]<=p[3]+p[6]]])
 return dict(opaqueExact=unknown(ap,a)==unknown(bp,b),nonpathEqual=without(ar)==without(br),paths=[[x for x in r['strings']if x[0]in[15,29]]for r in br],poolMappings=pools,sections=[len(ass),len(bss)],phdrs=[len(ap),len(bp)],sourceSha=sha(a),sha=sha(b))
