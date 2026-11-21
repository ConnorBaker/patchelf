import hashlib,subprocess,os,sys,json,tempfile,shutil
from pathlib import Path
from argparse import ArgumentParser
parser=ArgumentParser()
for key in ['root','sdk','parent','qemu','loader']:
 parser.add_argument('--'+key,required=True,type=Path)
args=parser.parse_args()
root=args.root.resolve();w=root/'work';f=root/'fixtures';sdk=args.sdk.resolve();base=args.parent.resolve()
env={**os.environ,'PATH':str(sdk)+':'+os.environ['PATH']}
def run(args,cwd,env1):return subprocess.run(args,env=env1,cwd=cwd,capture_output=True,text=True)
def sha(b):return hashlib.sha256(b).hexdigest()
results={}; markers={}
(w/'Driver.lean').write_text('import Patchelf.Main\n')
for src in ['versioned','absent.so','libconsumer.so']:
 input=f/src
 env1={**env,'LEAN_PATH':str(w)+':'+str(base),'ELF_INPUT':str(input)}
 q=run([sdk/'lean','-DwarningAsError=true','OrdinaryCases.lean'],w,env1);assert not q.returncode,q.stderr
 markers[src]=q.stdout.splitlines()
 for text in ['.','$ORIGIN/libs']:
  for linux in [False,True]:
   for force in [False,True]:
    expected=Path(str(input)+'.'+str(linux).lower()+'.'+str(force).lower()+'.'+str(len(text)))
    for tag,lp in [('f664',str(base)),('candidate',env1['LEAN_PATH'])]:
     target=root/'published';target.write_bytes(b'sentinel\n');target.chmod(0o640)
     argv=['--set-os-abi','Linux' if linux else 'SYSV']+(['--force-rpath'] if force else [])+['--set-rpath',text,'--output',target,input]
     cmd=run([sdk/'lean','--run',w/'Driver.lean',*argv],w,{**env,'LEAN_PATH':lp})
     data=target.read_bytes();k=':'.join([src,text,str(linux),str(force),tag]); results[k]=[cmd.returncode,sha(data),len(data),cmd.stderr.rstrip()]
     if src=='libconsumer.so' and text!='.':assert cmd.returncode==1 and data==b'sentinel\n'
     else:
      assert cmd.returncode==0,cmd.stderr
      if src!='libconsumer.so':assert data==expected.read_bytes(),k
(root/'public.json').write_text(json.dumps(results,sort_keys=True,indent=2)+'\n')
(root/'qualified.json').write_text(json.dumps(markers,sort_keys=True,indent=2)+'\n')
print('48 literal actions verified; source admissions and fallback comparisons collected',flush=True)
with tempfile.TemporaryDirectory() as tmp:
 p=Path(tmp);q=p/'qemu';shutil.copy(args.qemu,q)
 (p/'guest/lib').mkdir(parents=True);(p/'libs').mkdir()
 shutil.copy(args.loader,p/'guest/lib/ld-linux.so.2')
 shutil.copy(f/'app',p/'app');(p/'app').chmod(0o755)
 data={}
 for file in sorted(f.glob('absent.so.*')):
  shutil.copy(file,p/'libconsumer.so');sub=(p/'libs') if file.suffix=='.12' else p
  old=(p if sub!=p else p/'libs')/'libdep.so';old.unlink(missing_ok=True)
  shutil.copy(f/'libdep.so',sub/'libdep.so')
  def load():return run([q,'-L','guest','-E','LD_DEBUG=bindings','./app'],p,{'PATH':env['PATH'],'LC_ALL':'C'})
  got=load();msg=[s.split(':',1)[1].strip().replace(str(p),'GUEST') for s in got.stderr.splitlines() if 'libconsumer.so [0] to' in s and 'answer' in s]
  assert got.returncode==42 and len(msg)==1 and ('libs/libdep.so' in msg[0])==(sub!=p),(got.returncode,msg)
  (sub/'libdep.so').unlink()
  missing=load();assert missing.returncode==127 and 'libdep.so: cannot open' in missing.stderr,missing.stderr
  data[file.name]=[got.returncode,msg[0],missing.returncode]
(root/'guest.json').write_text(json.dumps(data,indent=2)+'\n')
print('16 real guest runs verified',flush=True)
