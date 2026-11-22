"""Exercise actual enrolled normal file actions, their candidate predictions and refusal effects."""
from pathlib import Path
import sys,os,struct,json,hashlib,subprocess as sp,tempfile
D,sdk=map(Path,sys.argv[1:]);up=D/'upper';env=os.environ|{'LEAN_PATH':str(D)+':'+str(up)};sha=lambda b:hashlib.sha256(b).hexdigest();run=lambda script,*a:sp.run([sdk/'lean','--run',script,*a],env=env,capture_output=True,text=True)
seen={}
with tempfile.TemporaryDirectory(prefix='patchelf-entry-bit-') as td:
 w=Path(td);src=w/'input';out=w/'output';old=(D/'watched').read_bytes()
 def edit(b,i):
  d=bytearray(b);struct.pack_into('<I',d,0x16c,0x53000000|(i<<16)|(i<<10));return d
 for bit in range(8):
  original=edit(old,bit);src.write_bytes(original);src.chmod(0o755)
  before=sp.run([src]).returncode
  expect=run(D/'BitCommand.lean','predict','bit',src);expect.check_returncode()
  i,b,f,m,fit,move=expect.stdout.strip().split();assert (int(i),int(b),int(f),int(m))==(bit,114,88,0);fit=fit=='true';move=move=='true'
  out.write_bytes(b'sentinel');out.chmod(0o755)
  p=run(D/'BitCommand.lean','ordinary','bit',src,'--set-rpath','x','--output',out,src)
  assert not p.stdout and src.read_bytes()==original
  status=None
  if fit or move:
   p.check_returncode();status=sp.run([out]).returncode
   expected=edit((D/('plain.bit' if fit else 'later.exit')).read_bytes(),bit)
   assert out.read_bytes()==expected and before==status,(bit,p.stderr,sha(out.read_bytes()))
  else:assert p.returncode==1 and out.read_bytes()==b'sentinel' and p.stderr=='patchelf: changed enrolled entry exit\n',(bit,p.stderr)
  seen[str(bit)]={'source':sha(original),'originalExit':before,'sourceFit':fit,'sourceMove':move,'commandStatus':p.returncode,'actualExit':status,'result':sha(out.read_bytes())}
 src.write_bytes(old)
 for mode,flags in [('short',['--set-rpath','/x']),('stored',['--force-rpath','--set-rpath','GLIBC_PRIVATE']),('long',['--force-rpath','--set-rpath','$ORIGIN/../lib'])]:
  loader=D/'glibc';out.write_bytes(b'sentinel')
  p=run(D/'GenericMain.lean',loader,*flags,'--output',out,loader)
  assert p.returncode==1 and out.read_bytes()==b'sentinel' and 'active search path' in p.stderr,(mode,p.stderr)
  seen['glibc-'+mode]=p.stderr.strip()
 for label,profile,dest in [('unchanged','plain',out),('denied','byte',out),('io','bit',w/'directory')]:
  if label=='io':dest.mkdir()
  else:dest.write_bytes(b'sentinel')
  p=run(D/'BitCommand.lean','ordinary',profile,src,'--set-rpath','x','--output',dest,src)
  if label=='unchanged':assert not p.returncode and dest.read_bytes()==(D/'plain.bit').read_bytes()
  if label=='denied':assert p.returncode and dest.read_bytes()==b'sentinel'
  if label=='io':assert p.returncode and dest.is_dir() and 'directory' in p.stderr
  seen[label]={'status':p.returncode,'stderr':p.stderr.replace(str(dest),'<dest>')}
(D/'contexts.json').write_text(json.dumps(seen,sort_keys=True,indent=2)+'\n')
