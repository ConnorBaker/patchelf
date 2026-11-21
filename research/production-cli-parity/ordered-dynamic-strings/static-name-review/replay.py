import pathlib,struct,subprocess,json,hashlib,argparse,gzip,tempfile
ap=argparse.ArgumentParser();ap.add_argument('--native',required=True,type=pathlib.Path);ap.add_argument('--output',required=True,type=pathlib.Path);args=ap.parse_args()
A=args.output;A.mkdir(parents=True,exist_ok=True);src=gzip.decompress((pathlib.Path(__file__).parent/'original.gz').read_bytes());native=args.native
assert hashlib.sha256(src).hexdigest()=='c9a834d5edea054edaf273129ac5adecee31fbf0062ea3f48cbc79620759c445'
assert hashlib.sha256(native.read_bytes()).hexdigest()=='c5f0be9097aefe027baf43691c54b194a8a67cbea0c477401607826d8754b662'

def u(b,o,n=4):return int.from_bytes(b[o:o+n],'little')
def tables(b):
 sh=u(b,32);ent=u(b,46,2);n=u(b,48,2)
 return [[u(b,sh+i*ent+j*4) for j in range(10)] for i in range(n)]
def names(b):
 ss=tables(b);out=[]
 for i,s in enumerate(ss):
  if s[1]!=2:continue
  if s[6]>=len(ss):return ['error link']
  st=ss[s[6]];pool=b[st[4]:st[4]+st[5]];ns=[]
  for j in range(s[5]//16):
   x=u(b,s[4]+j*16);end=pool.find(b'\0',x);ns.append({'unnamed':True} if x==0 else {'invalid':x} if x>=len(pool) or end<0 else pool[x:end].hex())
  out.append((i,s[6],ns))
 return out
ss=tables(src);sym=next(i for i,s in enumerate(ss) if s[1]==2);sh=u(src,32);tab=ss[sym];st=ss[tab[6]];dyn=next(s for s in ss if s[1]==6)
def field(k,v):return(sh+40*sym+4*k,v)
vs={'base':[],'link-dynstr': [field(6,dyn[6])], 'bad-link':[field(6,255)],'wrong-pool-kind':[(sh+40*tab[6]+4,1)],'stride32':[field(9,32)],'size16':[field(5,16)],'empty':[field(5,0)]}
for ix in [0,1,10,31,st[5]-1,st[5],2**32-1]:vs['name7-'+str(ix)]=[(tab[4]+7*16,ix)]
for ix in [0,1,2,3,4,5,6,7,8,9,10,11,12,13]:
 vs['alias-dynvalue-'+str(ix)]=[field(4,dyn[4]+ix*8+4),field(5,16)]
for off in [4125,4124,20508,21924,28504,28512,28500]:
 vs['alias-write-'+str(off)]=[field(4,off),field(5,16)]
res=[]
for key,edits in vs.items():
 b=bytearray(src)
 for pos,val in edits:b[pos:pos+4]=val.to_bytes(4,'little')
 f=A/key;f.write_bytes(b);o=A/(key+'.out');r=subprocess.run([native,'--set-rpath','$ORIGIN/a','--replace-needed','libchoice.so','VER_2','--output',str(o),str(f)],capture_output=True)
 after=names(o.read_bytes()) if o.exists() else None
 res.append({'case':key,'edits':edits,'source_sha':hashlib.sha256(b).hexdigest(),'status':r.returncode,'diagnostic':r.stderr.decode(errors='replace')[-300:],'before':names(b),'after':after,'same_names': names(b)==after if after is not None else None})
(A/'results.json').write_text(json.dumps({'source':hashlib.sha256(src).hexdigest(),'native':hashlib.sha256(native.read_bytes()).hexdigest(),'cases':res},indent=2)+'\n')
for r in res:print(r['case'],r['status'],r['same_names'],r['diagnostic'][:100])
