"""Execute each published MIPS package, relocate it, then withdraw its transitive provider."""
import gzip, hashlib, json, os, pathlib, shutil, subprocess, sys, tempfile
from pathlib import Path
d=Path(sys.argv[1]);base='research/production-cli-parity/foreign-official-mips-pages/'
def blob(spec):return gzip.decompress(subprocess.check_output(['git','show',spec]))
def sha(b):return hashlib.sha256(b).hexdigest()
source=blob('a3e5efa115fcc7e6d299c521a2d45363f3c87d4c:'+base+'mode-only/native-799efe3a/fixtures/free.elf.gz')
provider=blob('a3e5efa115fcc7e6d299c521a2d45363f3c87d4c:'+base+'mode-only/native-799efe3a/fixtures/provider.elf.prepared.gz')
bar=blob('471decca:'+base+'version-filename-origin/libbar.gz')
q=d/'usr/bin/qemu-mipsel-static'; rt=d/'usr/mipsel-linux-gnu';result={'guest':sha(q.read_bytes()),'libc':sha((rt/'lib/libc.so.6').read_bytes()),'ld':sha((rt/'lib/ld.so.1').read_bytes()),'inputs':list(map(sha,[source,provider,bar])),'editors':{}}
def run(program,dirpath=None):
 env={'LC_ALL':'C'}
 args=[q,'-L',rt]
 if dirpath:args+=['-E','LD_LIBRARY_PATH='+str(dirpath)]
 p=subprocess.run([*args,program],capture_output=True,env=env)
 return dict(rc=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode().replace(str(program),'$APP'))
with tempfile.TemporaryDirectory() as tmp:
 root=Path(tmp)
 for label in ['candidate','previous','reference']:
  case=result['editors'][label]={};pack=root/label;libs=pack/'libs';libs.mkdir(parents=True)
  main=pack/'app';foo=libs/'libfoo.so';b=libs/'libbar.so'
  for f,raw in [(main,source),(foo,provider),(b,bar)]:f.write_bytes(raw);f.chmod(0o755)
  case['originalProviderControl']=run(main,libs)
  outputs=[]
  for f,path in [(main,'$ORIGIN/libs'),(foo,'$ORIGIN')]:
   dst=f.with_name(f.name+'.out');dst.write_bytes(b'sentinel');dst.chmod(0o755)
   p=subprocess.run([d/label,'--set-os-abi','linux','--set-rpath',path,'--output',dst,f],capture_output=True)
   data=dst.read_bytes()
   outputs.append(dict(rc=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode(),output=sha(data),abi=data[7] if p.returncode==0 else None))
   if p.returncode==0:dst.replace(f)
  case['groupedResults']=outputs
  if all(r['rc']==0 for r in outputs):
   case['published']=run(main);moved=pack.with_name(label+'-relocated');pack.rename(moved);case['moved']=run(moved/main.name)
   (moved/'libs/libbar.so').unlink();case['withdrawn']=run(moved/main.name)
(d/'guest.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result['editors'],indent=1))
