"""Replay the compiler-generated executable, request and stderr discriminator from local case 60."""
import hashlib,json,os,subprocess,sys
from pathlib import Path
old,new,reference,out=map(lambda a:Path(a).resolve(),sys.argv[1:]);out.mkdir()
def run(args,env=None):
 p=subprocess.run(args,capture_output=True,env=env);return dict(rc=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode())
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
native=out/'native'
subprocess.run(['cc','-x','c','-','-o',native],input=b'#include <stdio.h>\nint main(void){puts("ok");}\n',check=True)
path='/foo:/bar:/xxxxxxxxxxxxxxx'
r={'source':sha(native),'sourceGuest':run([native]),'sourcePath':run([reference,'--print-rpath',native]),'runs':{}}
for name,exe in [('3b',old),('fc6',new),('C++',reference)]:
 for mode in ['ordinary','debug','environment']:
  target=out/(name+'-'+mode+'.elf');opt=['--debug'] if mode=='debug' else []
  e=os.environ.copy();e.pop('PATCHELF_DEBUG',None)
  if mode=='environment':e['PATCHELF_DEBUG']='1'
  record=run([exe,*opt,'--set-rpath',path,'--output',target,native],e)
  record.update(output=sha(target),size=target.stat().st_size,readback=run([reference,'--print-rpath',target]),guest=run([target]))
  r['runs'][name+'-'+mode]=record
assert r['source']==sha(native)
(out/'result.json').write_text(json.dumps(r,indent=2)+'\n')
