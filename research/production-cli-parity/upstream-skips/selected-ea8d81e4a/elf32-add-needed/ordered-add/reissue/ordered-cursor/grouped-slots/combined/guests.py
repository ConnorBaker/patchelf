"""Check loader execution and the two C traversals; execute ordinary or eager binding."""
import hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
data,out,kit,dest=map(Path,sys.argv[1:])
cases=json.loads((out.parent/'results.json').read_bytes())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='grouped-dependency-guests-') as tmp:
 d=Path(tmp);providers=d/'lib';providers.mkdir()
 for n in ['libfoo.so','libbar.so']:shutil.copy2(data/n,providers/n)
 for n in ['qemu-i386-static','ld-linux.so.2','libc.so.6']:shutil.copy2(kit/n,providers/n)
 facts=[]
 for r in cases:
  exe=d/'client';shutil.copyfile(out/(r['input']+'-'+r['case']),exe);exe.chmod(0o755);assert sha(exe)==r['sha']
  for eager in [False,True]:
   env={'LC_ALL':'C','PATH':os.defpath}
   if eager:env['LD_BIND_NOW']='1'
   p=subprocess.run([providers/'qemu-i386-static',providers/'ld-linux.so.2','--inhibit-cache','--library-path',providers,exe],capture_output=True,env=env,text=True)
   expected=' '.join(r['expected'])
   assert (p.returncode,p.stdout,p.stderr)==(0,'_DYNAMIC '+expected+'\nPT_DYNAMIC '+expected+'\n',''),(r,p)
   facts.append([r['input'],r['case'],eager,p.returncode,p.stdout,p.stderr])
 dest.write_text(json.dumps({'runtime':{p.name:sha(p) for p in providers.iterdir()},'guests':facts},indent=2)+'\n')
 print(f'{len(facts)} genuine loader runs returned 0 with both expected printed lists and empty stderr.')
