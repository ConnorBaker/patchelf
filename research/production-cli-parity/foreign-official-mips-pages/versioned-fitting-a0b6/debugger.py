"""Inspect the actual MIPS debugger store and late path bytes through a preload constructor."""
import gzip,hashlib,json,os,struct,subprocess,sys,tempfile
from pathlib import Path
# Existing, reproducibly recovered package members; no root install required.
repo,first,final,cpp,qemu,sysroot,binutils,output=map(Path,sys.argv[1:])
def member(name):return gzip.decompress(subprocess.check_output(['git','-C',repo,'show','471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+name+'.gz']))
src=member('source');providers={n:member(n)for n in ['libfoo','libbar']}
def maps(b,kind):
 u=lambda n:struct.unpack_from('<I',b,n)[0]
 return [(i,struct.unpack_from('<8I',b,i))for i in range(u(28),u(28)+32*struct.unpack_from('<H',b,44)[0],32) if u(i)==kind]
def variant(label):
 b=bytearray(src);u=lambda n:struct.unpack_from('<I',b,n)[0];put=lambda n,v:struct.pack_into('<I',b,n,v)
 (_,dyn),=maps(b,2);base,va,n=dyn[1],dyn[2],dyn[4];rows={u(i):i for i in range(base,base+n,8)if u(i)}
 def val(k):return u(rows[k]+4)
 addr=val(5)+val(15);aligned=(addr+3)&~3;physical=next(p[1]+aligned-p[2] for _,p in maps(b,1)if p[2]<=aligned<p[2]+p[4]);rel=rows[0x70000035];absrow=rows[0x70000016];safe=val(0x70000016)
 if label in ('rel-same-rw','abs-same-rw'):
  for j,p in maps(b,1):
   if p[2]<=addr<p[2]+p[4]:put(j+24,p[6]|2)
 if label=='rel-other-va':
  j,_=maps(b,0)[0];struct.pack_into('<8I',b,j,1,0,0x1500000,0x1500000,0x7d8,0x7d8,6,0x10000)
 word=0x1500000+physical if label=='rel-other-va' else aligned
 if label.startswith('abs-'):
  put(rel,0x70000005);put(rel+4,0);put(absrow+4,word)
 elif label.startswith('rel-'):put(rel+4,(word-(va+rel-base))%2**32)
 elif label=='ignored-abs':put(absrow+4,word);word=safe
 else:word=safe
 return bytes(b),addr,word
def capture(args,env=None):
 p=subprocess.run(args,capture_output=True,env=env);return dict(exit=p.returncode,stdout=p.stdout.decode(errors='replace'),stderrHex=p.stderr.hex())
paths={'first':first,'final':final,'cpp':cpp}
env={k:v for k,v in os.environ.items() if k not in ['QEMU_SET_ENV','LD_PRELOAD','LD_LIBRARY_PATH']};prefix=binutils/'cross-mips/prefix/usr'
toolenv=dict(env,LD_LIBRARY_PATH=str(prefix/'lib/aarch64-linux-gnu'))
rows=[]
with tempfile.TemporaryDirectory() as tmp:
 w=Path(tmp)
 for name in ['original','ignored-abs','rel-same-rw','abs-same-rw','rel-same-ro','abs-same-ro','rel-other-va']:
  case=w/name;case.mkdir();srcfile=case/'source';b,addr,word=variant(name);srcfile.write_bytes(b);srcfile.chmod(0o755)
  asm=case/'read.S';obj=case/'read.o';pre=case/'read.so';instructions=['.set noreorder','.text','.globl report_paths','.ent report_paths','report_paths:']
  for address,size in [(addr,13),(word,4)]:
   instructions+=['li $v0,4004','li $a0,2',f'li $a1,{address}',f'li $a2,{size}','syscall']
  instructions+=['jr $ra','nop','.end report_paths'];asm.write_text('\n'.join(instructions)+'\n')
  subprocess.run([prefix/'bin/mipsel-linux-gnu-as','-EL','-32','-march=mips32r2','-KPIC','-o',obj,asm],env=toolenv,check=True)
  subprocess.run([prefix/'bin/mipsel-linux-gnu-ld.bfd','-shared','-init','report_paths','-o',pre,obj],env=toolenv,check=True)
  for writer,exe in [('source',None),*paths.items()]:
   dest=case/writer if writer!='source' else case/'unmodified';libs=dest/'libs';libs.mkdir(parents=True)
   for n,data in providers.items():(libs/(n+'.so')).write_bytes(data)
   out=dest/'app'
   if exe is None:out.write_bytes(b);out.chmod(0o755);cmd=None
   else:cmd=capture([exe,'--force-rpath','--set-rpath','$ORIGIN/libs','--output',out,srcfile])
   row=dict(source=name,writer=writer,inputSHA=hashlib.sha256(b).hexdigest(),pathVA=hex(addr),debugVA=hex(word),command=cmd)
   if out.is_file():
    row['outputSHA']=hashlib.sha256(out.read_bytes()).hexdigest()
    empty=[] if exe else ['-E','LD_LIBRARY_PATH='+str(libs)]
    for k,observer in [('plain',[]),('late',['-E','LD_PRELOAD='+str(pre)])]:
     row[k]=capture([qemu,'-L',sysroot,*empty,*observer,out],env)
    dest.rename(case/(dest.name+'-moved'));moved=case/(dest.name+'-moved')
    empty=[] if exe else ['-E','LD_LIBRARY_PATH='+str(moved/'libs')]
    row['relocated']=capture([qemu,'-L',sysroot,*empty,moved/'app'],env)
   else:row['notPublished']=True
   rows.append(row)
output.write_text(json.dumps(rows,indent=2)+'\n')
for r in rows:
 if r['writer'] in ['first','final','cpp']:print(r['source'],r['writer'],r['command']['exit'],r.get('plain',{}).get('exit'),r.get('late',{}).get('stderrHex','')[:34])
