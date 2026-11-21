import pathlib,struct,subprocess,os,json,hashlib,sys
D=pathlib.Path(sys.argv[1]).resolve()
LIBC=pathlib.Path(sys.argv[2]).resolve()
src=(D/'bin/ld-original').read_bytes()
u16=lambda p:struct.unpack_from('<H',src,p)[0]
u64=lambda p:struct.unpack_from('<Q',src,p)[0]
phoff=u64(32);phnum=u16(56);shoff=u64(40);shnum=u16(60)
phs=[struct.unpack_from('<IIQQQQQQ',src,phoff+56*i)for i in range(phnum)]
pi=next(i for i,p in enumerate(phs)if p[0]==2);dyn=phs[pi];rows=[]
for off in range(dyn[2],dyn[2]+dyn[5],16):
 t,v=struct.unpack_from('<QQ',src,off)
 if t==0:break
 rows.append((t,v))
ptr=dict(rows)[5];length=dict(rows)[10]
pooloff=next(p[2]+ptr-p[3]for p in phs if p[0]==1 and p[3]<=ptr and ptr+length<=p[3]+p[5])
pool=src[pooloff:pooloff+length]+b'$ORIGIN/../lib\0'
first=next(i for i,p in enumerate(phs)if p[0]==1 and p[2]==0)
newpos=(phs[first][2]+phs[first][5]+7)//8*8
assert newpos+len(pool)<next(p[2]for p in phs[first+1:] if p[0]==1)
assert not any(src[newpos:newpos+len(pool)])
rec={'source_sha256':hashlib.sha256(src).hexdigest(),'source_rows':len(rows),'slots':dyn[5]//16,'dynamic_file':dyn[2],'dynamic_va':dyn[3],'pool_file':newpos,'pool_va':newpos,'pool_size':len(pool),'runs':[]}
for tag,name in [(24,'neutral-bind-now'),(15,'spare-rpath'),(29,'spare-runpath')]:
 out=bytearray(src);out[newpos:newpos+len(pool)]=pool
 for p in [phoff+56*first+32,phoff+56*first+40]:struct.pack_into('<Q',out,p,newpos+len(pool))
 for i in range(shnum):
  p=shoff+64*i
  if u64(p+16)==ptr and u64(p+24)==pooloff and struct.unpack_from('<I',src,p+4)[0]==3:
   for q,v in [(p+16,newpos),(p+24,newpos),(p+32,len(pool))]:struct.pack_into('<Q',out,q,v)
 newrows=[(tag,length if tag in [15,29]else 0)]+[(t,newpos if t==5 else len(pool)if t==10 else v)for t,v in rows]+[(0,0)]
 assert len(newrows)*16<=dyn[5]
 out[dyn[2]:dyn[2]+dyn[5]]=b''.join(struct.pack('<QQ',t,v)for t,v in newrows).ljust(dyn[5],b'\0')
 file=D/'bin'/name;file.write_bytes(out);file.chmod(0o755)
 for explicit in [False,True]:
  cmd=[str(file),'--inhibit-cache']+(['--library-path',str(D/'lib')+':'+str(LIBC)]if explicit else [])+[str(D/'bin/guest')]
  env={k:v for k,v in os.environ.items()if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','LD_AUDIT','LD_DEBUG','LD_DEBUG_OUTPUT']};r=subprocess.run(cmd,env=env,capture_output=True,text=True);rec['runs'].append(dict(tag=tag,name=name,explicit=explicit,status=r.returncode,stdout=r.stdout,stderr=r.stderr,sha256=hashlib.sha256(out).hexdigest()))
(D/'spare.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec,indent=2))
