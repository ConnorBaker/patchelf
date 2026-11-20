from pathlib import Path
import hashlib,json,struct,sys,subprocess
import argparse
cli=argparse.ArgumentParser(description="Construct linked and independently mapped version-name controls.")
cli.add_argument('base',type=Path)
cli.add_argument('out',type=Path)
args=cli.parse_args()
base=args.base.resolve();w=args.out.resolve();w.mkdir(parents=True)
b0=(base/'source.so').read_bytes()
assert hashlib.sha256(b0).hexdigest()=='4fe9c8c8dddbb3b6b9d321d2804f3d000a69395071697d67f65d654077831360'
(w/'providers').symlink_to(base/'old');(w/'old').symlink_to(base/'old');(w/'new').symlink_to(base/'new')
def get(b,fmt,pos):return struct.unpack_from('<'+fmt,b,pos)
def put(b,fmt,pos,*vals):struct.pack_into('<'+fmt,b,pos,*vals)
def info(b):
 h=get(b,'16sHHIQQQIHHHHHH',0);ph=[(h[5]+h[9]*i,get(b,'II6Q',h[5]+h[9]*i)) for i in range(h[10])];sh=[(h[6]+h[11]*i,get(b,'II4QII2Q',h[6]+h[11]*i)) for i in range(h[12])];dyn=next(x for _,x in ph if x[0]==2);rs={}
 for pos in range(dyn[2],dyn[2]+dyn[5],16):
  tag,val=get(b,'QQ',pos)
  if not tag:break
  rs[tag]=(pos+8,val)
 return ph,sh,rs
def guest(f):
 q=subprocess.run([sys.executable,'-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())',str(f)],capture_output=True,text=True);return [q.returncode,q.stdout.strip(),q.stderr]
def sha(b):return hashlib.sha256(b).hexdigest()
old=b'$ORIGIN/providers:/obsolete/suffix/VERS_1';new=b'$ORIGIN/providers'
b=bytearray(b0);ph,sh,rs=info(b);ps,pool=next((p,x) for p,x in sh if x[1]==3 and x[3]==rs[5][1]);vs,ver=next((p,x) for p,x in sh if x[1]==0x6ffffffe)
raw=bytearray(b[pool[4]:pool[4]+pool[5]]);names=raw.index(b'VERS_1\0');oldidx=len(raw);raw.extend(old+b'\0');tail=oldidx+old.rindex(b'VERS_1')
# Point both named and loaded strings at the same relocated pool.
newpool=0xa00;b[newpool:newpool+len(raw)]=raw
put(b,'QQQ',ps+16,newpool,newpool,len(raw));put(b,'Q',rs[5][0],newpool);put(b,'Q',rs[10][0],len(raw))
put(b,'QQ',rs[15][0]-8,29,oldidx)
first=next((p,x) for p,x in ph if x[0]==1 and x[2]==0);put(b,'QQ',first[0]+32,newpool+len(raw),newpool+len(raw))
# Relocate section symbols of the two relocated sections at each source.
def sectionaddr(t,orig,addr):
 for _,tab in sh:
  if tab[1] not in [2,11]:continue
  for i in range(tab[5]//24):
   pos=tab[4]+24*i
   if t[pos+4]%16==3 and get(t,'Q',pos+8)[0]==orig:put(t,'Q',pos+8,addr)
sectionaddr(b,pool[3],newpool)
def vector(live):
 off=ver[4];v=bytearray(80);v[:16]=b[off:off+16];put(v,'I',8,32)
 # The gaps contain a decoy vna_name pointing into the path. Only reachable links count.
 put(v,'I',16+8,tail);put(v,'I',48+8,tail)
 _,cnt,_,aux,_=get(b,'HHIII',off);assert cnt==2
 pos=off+aux
 for i,at in enumerate([32,64]):
  v[at:at+16]=b[pos:pos+16];_,_,_,s,nxt=get(b,'IHHII',pos)
  if raw[s:raw.index(0,s)]==b'VERS_1':put(v,'I',at+8,tail if live else names)
  put(v,'I',at+12,32 if i==0 else 0);pos+=nxt
 return v
r={}
for geom in ['agreed','distinct','page']:
 for n,runtime in [(False,False),(False,True),(True,False),(True,True)]:
  if geom=='agreed' and n!=runtime:continue
  t=bytearray(b);nt,rt=vector(n),vector(runtime)
  if geom=='page':
   t.extend(bytes(0x30100-len(t)));nom,mapped,addr=0x20000,0x30000,0x40000
   ids=[next(p for p,x in ph if x[0]==tag) for tag in [0x6474e550,0x6474e551]]
   put(t,'II6Q',ids[0],1,4,nom,addr,addr,80,80,0x10000)
   put(t,'II6Q',ids[1],1,4,mapped+0x70,addr+0x70,addr+0x70,1,1,0x10000)
   vptr=addr
  else:nom=addr=0x700;mapped=nom if geom=='agreed' else 0x800;vptr=mapped
  put(t,'QQQ',vs+16,addr,nom,80);put(t,'Q',rs[0x6ffffffe][0],vptr);sectionaddr(t,ver[3],addr);t[nom:nom+80]=nt;t[mapped:mapped+80]=rt
  key=f'{geom}-{int(n)}{int(runtime)}';p=w/(key+'.so');p.write_bytes(t);inv=guest(p)
  # Overwrite selected path as if nominal-only data grants full range.
  u=bytearray(t);lo=newpool+oldidx;u[lo:lo+len(old)+1]=new+b'\0'+b'X'*(len(old)-len(new)-1)+b'\0';q=w/(key+'-unchecked.so');q.write_bytes(u);bad=guest(q)
  r[key]={'src':sha(t),'sourceGuest':inv,'nominal':n,'runtime':runtime,'unchecked':bad,'uncheckedSha':sha(u),'runtimeRoot':vptr,'sectionVA':addr,'sectionOffset':nom,'mappedOffset':mapped}
  assert inv==[0,'35 99',''],(key,inv)
  assert (bad[0]!=0)==runtime,(key,bad)
for geom in ['agreed','distinct','page']:
 key=geom+'-00';t=bytearray((w/(key+'.so')).read_bytes())
 lo=newpool+oldidx;stop=lo+len(old)
 assert t[stop-6:stop]==b'VERS_1';t[stop-6:stop]=b'NOHITS';q=w/(geom+'-decoy.so');q.write_bytes(t)
 u=bytearray(t);u[lo:stop+1]=new+b'\0'+b'X'*(len(old)-len(new)-1)+b'\0';f=w/(geom+'-decoy-unchecked.so');f.write_bytes(u)
 r[geom+'-decoy']={**r[key],'src':sha(t),'sourceGuest':guest(q),'unchecked':guest(f),'uncheckedSha':sha(u)}
(w/'sources.json').write_text(json.dumps(r,indent=2));print('passed',len(r))

cases=r
for k,r in cases.items():
 src=(w/(k+'.so')).read_bytes();out=bytearray((w/(k+'-unchecked.so')).read_bytes());loc=src.index(b'$ORIGIN/providers:/obsolete/suffix/');end=src.index(0,loc)
 if r['nominal'] or r['runtime']:out[end-6:end+1]=src[end-6:end+1]
 (w/(k+'-fitted.so')).write_bytes(out)
