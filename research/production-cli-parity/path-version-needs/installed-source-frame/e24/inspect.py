import json,struct,hashlib,sys,pathlib
j=json.load(open(sys.argv[1])); out={}
for k,s in j['sources'].items():
 b=pathlib.Path(s['path']).read_bytes()
 assert hashlib.sha256(b).hexdigest()==s['sha256']
 u=lambda fmt,i:struct.unpack_from('<'+fmt,b,i)
 tab=u('Q',40)[0];stride,n,names=u('HHH',58)
 secs=[u('IIQQQQIIQQ',tab+i*stride) for i in range(n)]
 pool=next(t for t in secs if t[1]==11); st=secs[pool[6]]; strings=b[st[4]:st[4]+st[5]]
 objects=[]
 for i in range(pool[5]//pool[9]):
  name,info,vis,sec,value,size=u('IBBHQQ',pool[4]+i*pool[9])
  if info%16==1 and size and 0<sec<len(secs) and secs[sec][2]&2:objects.append([i,size,strings[name:].split(b'\0',1)[0].decode('utf8','replace')[:100]])
 ver=[]
 for t in secs:
  if t[1]!=0x6ffffffe:continue
  p=t[4]
  for _ in range(t[7]):
   revision,naux,provider,aux,nxt=u('HHIII',p);q=p+aux
   ver.append((strings[provider:].split(b'\0',1)[0].decode(),revision,naux))
   for _ in range(naux):
    h,fl,idx,name,nauxnext=u('IHHII',q);q+=nauxnext
   p+=nxt
 requests={kind:j['results'][f'{k}-cpp-{kind}']['request'] for kind in ('fitting','growing','existing')}
 requests['last-dir']=requests['existing'].rsplit(':',1)[-1]
 out[k]=dict(sha=s['sha256'],poolSize=len(strings),sizedAllocatedDynamicObjects=len(objects),objectExample=objects[:1],requirements=ver,requests={k:dict(size=len(v.encode()),firstOffset=strings.find(v.encode()+b'\0'),suffix=v if k=='last-dir' else None) for k,v in requests.items()})
print(json.dumps(out,indent=2))
