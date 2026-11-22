"""Run from the repository with a compiled candidate VM entry and two native editors."""
import gzip,hashlib,importlib.util,json,os,shutil,struct,subprocess as sp,sys
from pathlib import Path
sys.dont_write_bytecode = True
r,w,lean,main,old,up,ffi=map(Path,sys.argv[1:]); ref=r/'research/production-cli-parity/add-rpath-composition/role-transfer/replay.py'
sys.dont_write_bytecode=True
spec=importlib.util.spec_from_file_location('prior',ref); p=importlib.util.module_from_spec(spec); spec.loader.exec_module(p)
w.mkdir(parents=True,exist_ok=True); baseline=p.run(old,up,w)
def run(cmd): return sp.run(cmd,capture_output=True,text=True)
def guest(out):
 v=run([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())',out])
 return v.stdout.strip() if v.returncode==0 else 'missing provider' if 'libpkgdep.so' in v.stderr else v.stderr
(w/'withdrawn').rename(w/'libpkgdep.so')
cases=[(k.split(':',1)[0],v['component'],[]) for k,v in baseline['cases'].items()]
cases += [('control','x',['--force-rpath']),('path','x',['--force-rpath']),('split','x',['--force-rpath']),('control','',['--force-rpath']),('bad-hidden','x',[]),('control','x',['--print-rpath']),('control','x',['--set-soname','changed.so']),('client.so','x',['--set-soname','changed.so']),('control','x',['--set-os-abi','linux'])]
def hash_(f): return hashlib.sha256(f.read_bytes()).hexdigest()
record=[]
for n,(name,arg,flags) in enumerate(cases):
 src=w/name; out=w/'published'; before=p.observe(src); srcsha=hash_(src); line={}
 for group,cmd in [('previous',[old]),('trial',[lean,'--run',main]),('cpp',[up])]:
  out.write_bytes(b'sentinel'); os.chmod(out,0o640)
  q=run([*cmd,*flags,'--add-rpath',arg,'--output',out,src]); line[group]=dict(status=q.returncode,stderr=q.stderr.replace(str(w),'<work>'),stdout=q.stdout,sha=hash_(out))
  if q.returncode==0:
   line[group]['roles']=p.observe(out)
   if name in ['control','split','path','client.so'] and group!='cpp':
    assert run([old,'validate',out]).returncode==0; line[group]['guest']=guest(out)
    if not flags or flags==['--force-rpath']: assert line[group]['guest']=='37'
  else: assert out.read_bytes()==b'sentinel',(name,flags,group,q.stderr)
  assert hash_(src)==srcsha
 if line['previous']['status']==0: assert line['previous']==line['trial'],(name,flags,line)
 if name in ['control','split'] and arg=='x' and flags in [[],['--force-rpath']]:
  assert line['trial']['status']==0 and line['previous']['status']==1
  assert all(('RPATH' if flags else 'RUNPATH','$ORIGIN:x') in line['trial']['roles'][k] for k in ['linked','loaded'])
  assert all([x for x in before[k] if x[0] in ['SONAME','NEEDED']]==[x for x in line['trial']['roles'][k] if x[0] in ['SONAME','NEEDED']] for k in ['linked','loaded'])
 if name=='path' or any(k in flags for k in ['--set-soname','--set-os-abi','--print-rpath']): assert line['previous']==line['trial']
 record.append(dict(source=name,sourceSha=srcsha,arg=arg,flags=flags,before=before,results=line))
 print(name,repr(arg),flags,[(a,b['status']) for a,b in line.items()],file=sys.stderr,flush=True)
q=run([lean,'--run',main,'--add-rpath','x','--output',w/'withdraw-test',w/'control']); assert q.returncode==0
(w/'libpkgdep.so').rename(w/'withdrawn'); assert guest(w/'withdraw-test')=='missing provider'


def named_only(p,w,sections):
 b=p.read_bytes();sh=sections(b);h=sh['.dynstr'][2];pool=bytearray(b[h[4]:h[4]+h[5]]); i=pool.index(b'$ORIGIN\0');pool[i+1]=ord('N')
 (w/'fakepool').write_bytes(pool);sp.run(['objcopy','--rename-section','.dynstr=.rtpool',p,w/'rename'],check=True)
 out=w/'named-only';sp.run(['objcopy','--add-section',f'.dynstr={w}/fakepool',w/'rename',out],check=True)
 b=bytearray(out.read_bytes());h=sections(b)['.dynstr'][1];struct.pack_into('<I',b,h+4,3);out.write_bytes(b)

def digest(b):return hashlib.sha256(b).hexdigest()
def invoke(cmd,args,out,src):
 out.write_bytes(b'sentinel'); q=sp.run([*cmd,*args,'--output',out,src],capture_output=True)
 if q.returncode: assert out.read_bytes()==b'sentinel'
 return [q.returncode,q.stdout.hex(),q.stderr.decode().strip(),digest(out.read_bytes())]
def test(p,w,vm,old,up):
 cp=lambda a:sp.run(a,capture_output=True,check=True).stdout
 source=w/'control'; named_only(source,w,p.fixture.sections)
 # .dynstr is a nonallocated duplicate table. The original LOAD still backs the runtime pool.
 n=w/'named-only'; b=bytearray(n.read_bytes());h=p.fixture.sections(b)['.dynstr'][1];struct.pack_into('<QQ',b,h+8,0,0); sh=p.fixture.sections(b);struct.pack_into('<I',b,sh['.dynamic'][1]+40,sh['.linked_names'][0]);n.write_bytes(b)
 cp([old,'validate',n])
 assert p.observe(n)['named'][-1][1]=='$NRIGIN' and p.observe(n)['linked'][-1][1]=='$ORIGIN'
 prior=w/'previous-compound'
 cp([old,'--set-soname','changed.so','--set-rpath','$ORIGIN/p','--output',prior,w/'client.so'])
 assert cp([old,'--print-rpath',prior])==b'$ORIGIN/p\n'
 binary=w/'binary-match'; original=source.read_bytes()
 assert original.count(b'$ORIGIN:x\0')==2
 binary.write_bytes(original.replace(b'$ORIGIN:x\0',b'$ORIGIN:\xff\0'))
 raw=w/'raw'; output={}
 for label,src,operand in [('named-only',n,b'x'),('after-compound',prior,b'x'),('binary-match',binary,b'\xff'),('binary',source,b'x\xff'),('zero-tail',source,b'x\0extra'),('empty',source,b'')]:
  raw.write_bytes(operand); res={}
  for name,cmd in [('old',[old]),('vm',vm),('upstream',[up])]:
   out=w/f'{label}-{name}'; args=['--add-rpath','@'+str(raw)]; row=invoke(cmd,args,out,src);res[name]=row
   if row[0]==0:
    if name!='upstream':cp([old,'validate',out])
    row.append(cp([old,'--print-rpath',out]).hex())
  if label in ['named-only','after-compound']: assert res['old']==res['vm']
  if label=='binary-match':assert res['old'][0]==1 and res['vm'][0]==0 and bytes.fromhex(res['vm'][-1])==b'$ORIGIN:\xff\n'
  if label=='after-compound':assert bytes.fromhex(res['vm'][-1])==b'$ORIGIN/p:x\n'
  output[label]=dict(src=digest(src.read_bytes()),component=operand.hex(),outcomes=res)
 for name in ['control','split']:
  src=w/name; out=w/(name+'-transfer'); assert invoke(vm,['--add-rpath','x'],out,src)[0]==0
  get=lambda f:cp([old,'--print-needed',f]).decode().splitlines()
  def symbols(f):
   data=f.read_bytes(); info=p.fixture.sections(data); sec=info['.dynsym'][2]; ii,hh,ss=next(h for h in info.values() if h[0]==sec[6]); pool=data[ss[4]:ss[4]+ss[5]]
   syms=[struct.unpack_from('<I',data,i)[0] for i in range(sec[4],sec[4]+sec[5],sec[9])]
   return [pool[i:pool.index(0,i)].hex() for i in syms]
  s=symbols(src);assert s==symbols(out) and get(src)==get(out); output[name+'-readers']=dict(printedNeeded=get(out),declaredSymbolsHex=s,roles=p.observe(out))
 # A changed executable-mode operation after a successful write must remain one attempt.
 dest=w/'late-io'; dest.unlink(missing_ok=True)
 shim=w/'shim';shim.mkdir(exist_ok=True);chmod=shim/'chmod'
 chmod.write_text('#!/bin/sh\necho attempted >> "$RETRY_LOG"\necho controlled-chmod-failure >&2\nexit 51\n');chmod.chmod(0o755)
 log=w/'chmod.log';log.unlink(missing_ok=True)
 q=sp.run([*vm,'--add-rpath','x','--output',dest,src],env={**os.environ,'PATH':str(shim)+':'+os.environ['PATH'],'RETRY_LOG':str(log)},capture_output=True)
 assert q.returncode==1 and log.read_text()=='attempted\n' and dest.read_bytes()==out.read_bytes()
 output['late-chmod']=[q.returncode,q.stderr.decode(),digest(dest.read_bytes()),log.read_text()]
 return output

print(json.dumps(dict(cases=record,withdrawal=True,extra=test(p,w,[lean,'--load-dynlib='+str(ffi),'--run',main],old,up)),indent=1))
