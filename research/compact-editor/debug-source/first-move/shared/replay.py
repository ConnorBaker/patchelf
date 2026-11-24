"""Reconstruct f776, its strong-only comparison and the preferred-layout fallback on native AArch64 glibc."""
import hashlib,io,os,shutil,subprocess,sys,tarfile,tempfile
from pathlib import Path
import archived

HERE=Path(__file__).resolve().parent
ROOT=Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
BASE='f7763fd31721a74a294615d9f3f6bb98454c3d1c'
PREVIOUS='2b4b49d36b62690860414dd127f567be4f1f3208'

def git(*args):return subprocess.check_output(['git','-C',ROOT,*args])
def cmd(*args,cwd,env=None):
 result=subprocess.run(args,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 if result.returncode:raise RuntimeError(f'{args}\n{result.stdout}')
 return result.stdout

def build(dir,patch=None):
 dir.mkdir()
 with tarfile.open(fileobj=io.BytesIO(git('archive',BASE,'editor'))) as ar:ar.extractall(dir,filter='data')
 ed=dir/'editor'
 if patch:cmd('git','apply',HERE/patch,cwd=dir)
 b=ROOT/'editor/proofs/.lake/packages/batteries'
 if b.exists():
  assert cmd('git','rev-parse','HEAD',cwd=b).strip()=='4af7237d146261353907b06a01b6f3fc06cfa067'
  (ed/'proofs/.lake/packages').mkdir(parents=True);(ed/'proofs/.lake/packages/batteries').symlink_to(b)
 cmd('lake','build','patchelf',cwd=ed)
 exe=ed/'.lake/build/bin/patchelf'
 for name in ('debug_permissions.py','debug_move.py'):
  (ed/'tests'/name).write_bytes(git('show','d607ef7eb:editor/tests/'+name))
 if patch=='preferred.patch':cmd('git','apply',HERE/'maintained.patch',cwd=dir)
 if patch!='writer.patch':cmd('lake','-d','proofs','build',cwd=ed)
 return ed,exe

def proofs(ed,law,old=False):
 law.mkdir()
 archived.generate(ROOT,law/'Archived.lean')
 env=dict(os.environ,LEAN_PATH=str(law)+':'+cmd('lake','-d','proofs','env','printenv','LEAN_PATH',cwd=ed).strip())
 mods=['Archived','Identical'] if old else ['Archived','Window','Source','Admission','Readback','Both']
 for m in mods:
  if m!='Archived':shutil.copyfile(HERE/(m+'.lean'),law/(m+'.lean'))
  cmd('lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean',cwd=law,env=env)
 cmd('leanchecker','--fresh',mods[-1],cwd=law,env=env)
 return env

def check(work):
 controls=work/'ref';controls.mkdir()
 for f in ['patchelf.cc','patchelf.h','elf.h']:(controls/f).write_bytes(git('show',PREVIOUS+':src/'+f))
 cmd('c++','-std=c++17','-O0','-D_FILE_OFFSET_BITS=64','patchelf.cc','-o','patchelf',cwd=controls)
 reference=controls/'patchelf'
 stock,old=build(work/'base');strict,hard=build(work/'strict','writer.patch');editor,subject=build(work/'subject','preferred.patch')
 digests=[hashlib.sha256(a.read_bytes()).hexdigest() for a in [old,hard,subject]]
 assert [h[:12] for h in digests]==['1cf8e4d176e3','2dfefb3b0b16','d1a274f6dc0d'],digests
 proofs(stock,work/'historical',True);env=proofs(editor,work/'laws')
 env.update(PYTHONPATH=os.pathsep.join((str(HERE.parent),str(editor/'tests'))),PYTHONDONTWRITEBYTECODE='1')
 cases=work/'cases';cases.mkdir();pkg=cases/'package'
 print(cmd(sys.executable,HERE/'probe.py',cases,reference,old,subject,cwd=work,env=env))
 print(cmd(sys.executable,HERE/'edges.py',cases,reference,old,old,hard,subject,cwd=work,env=env))
 pies=work/'pies';pies.mkdir()
 print(cmd(sys.executable,HERE/'main.py',pies,reference,old,subject,cwd=work,env=env))
 for name,tag in [('relro-first-none.so','flag'),('relro-first-debug.so','flag'),('file-before.so','flag'),('relro-first-none.so','debug')]:
  src=pkg/name;out=pkg/'new'
  cmd(subject,'--add-debug-tag' if tag=='debug' else '--no-default-lib','--output',out,src,cwd=work)
  print(cmd('lean','--run',work/'laws/Readback.lean',src,out,tag,cwd=work,env=env).strip())
 ctl=work/'maintained.py'
 ctl.write_text('import comparison,debug_permissions,sys\nfrom pathlib import Path\n'
  'debug_permissions.check(*(Path(a) for a in sys.argv[1:]),comparison.run)\n')
 cmd(sys.executable,ctl,reference,subject,work,cwd=work,env=env)
 print('verified',BASE,*digests)
if __name__=='__main__':
 with tempfile.TemporaryDirectory(prefix='patchelf-move-shared-') as tmp:check(Path(tmp))
