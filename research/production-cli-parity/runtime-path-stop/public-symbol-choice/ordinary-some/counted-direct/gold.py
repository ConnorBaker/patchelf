from pathlib import Path
import subprocess,sys,struct,json,os,hashlib
src,provider,textfile,previous,editor,out=map(Path,sys.argv[1:]);out.mkdir(exist_ok=False)
b=src.read_bytes();e=struct.unpack_from('<Q',b,40)[0];w,n=struct.unpack_from('<HH',b,58);ss=[struct.unpack_from('<II4QII2Q',b,e+i*w) for i in range(n)]
table=next(s for s in ss if s[1]==2); st=table[4]+37*24; other=table[4]+2*24
nm=ss[table[6]];sp=b[nm[4]:nm[4]+nm[5]]
name,info,vis,idx,val,size=struct.unpack_from('<IBBHQQ',b,st)
assert sp[name:].split(b'\0')[0]==b'_DYNAMIC' and ss[idx][1]==6 and size==544 and ss[idx][5]==464
otherName=struct.unpack_from('<I',b,other)[0];dest=[]
for lab in ['original','rename','size-minus-one','section-extent','global','default-visible','independent-size-lo','independent-size-hi','independent-tag','foreign-owner']:
 data=bytearray(b)
 if lab=='rename':struct.pack_into('<I',data,st,otherName)
 if lab=='size-minus-one':struct.pack_into('<Q',data,st+16,size-1)
 if lab=='section-extent':struct.pack_into('<Q',data,st+16,ss[idx][5])
 if lab=='global':data[st+4]=0x11
 if lab=='default-visible':data[st+5]=0
 if lab=='foreign-owner':
  struct.pack_into('<H',data,st+6,22)
 if lab.startswith('independent-'):
  off={'independent-size-lo':200,'independent-size-hi':207,'independent-tag':192}[lab]
  struct.pack_into('<BBHQQ',data,other+4,1,2,idx,val+off,1)
 source=out/(lab+'.elf');source.write_bytes(data);source.chmod(0o755)
 for who,cli in [('previous',previous),('current',editor)]:
  dst=out/(lab+'-'+who);dst.write_bytes(b'SENTINEL');dst.chmod(0o755)
  cmd=subprocess.run([cli,'--set-rpath',textfile.read_text(),'--output',dst,source],capture_output=True)
  read=lambda p:subprocess.run([p],capture_output=True,env={**os.environ,'LD_LIBRARY_PATH':str(provider)})
  old=read(source);answer=read(dst) if cmd.returncode==0 else None
  changed=None
  if answer is not None:
   after=dst.read_bytes()
   assert len(after)>=ss[idx][4]+size
   changed=[j for j in range(size) if data[ss[idx][4]+j]!=after[ss[idx][4]+j]]
  dest.append(dict(case=lab,editor=who,status=cmd.returncode,stderr=cmd.stderr.decode(),source=hashlib.sha256(data).hexdigest(),original=[old.returncode,old.stdout.decode()],guest=[answer.returncode,answer.stdout.decode()] if answer else None,changed=changed,sentinel=dst.read_bytes()==b'SENTINEL'))
(out/'results.json').write_text(json.dumps(dest,indent=2)+'\n')
