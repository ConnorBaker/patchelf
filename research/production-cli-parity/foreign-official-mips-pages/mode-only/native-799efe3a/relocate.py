"""Load source RPATH, converted RUNPATH, restored RPATH and their actual providers before/after moving the package."""
import gzip,hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
d,repo=map(Path,sys.argv[1:])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
q=d/'guest/usr/bin/qemu-mipsel-static';sysroot=d/'guest/cross-mips/prefix/usr/mipsel-linux-gnu'
def invoke(*args):
 r=subprocess.run(args,capture_output=True,env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','LD_PRELOAD','QEMU_SET_ENV']})
 return [r.returncode,r.stdout.decode(errors='replace'),r.stderr.decode(errors='replace')]
def guest(main):return invoke(q,'-L',sysroot,main)
def provider(n):return gzip.decompress(subprocess.check_output(['git','-C',repo,'show',f'471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/{n}.gz']))
def prime(path,spelling):
 data=path.read_bytes();assert data.count(b'/nonexistent\0')==1
 assert len(spelling)<=12
 return data.replace(b'/nonexistent\0',spelling.ljust(13,b'\0'))
results=[]
with tempfile.TemporaryDirectory() as temp:
 t=Path(temp)
 for kind in ['free.elf','occupied.elf','provider.elf.occupied','provider.elf.prepared']:
  for name in ['candidate','previous','reference']:
   stage=t/'tree';stage.mkdir();libs=stage/'libs';libs.mkdir()
   main=stage/'main';foo=libs/'libfoo.so';bar=libs/'libbar.so';bar.write_bytes(provider('libbar'))
   isfoo=kind.startswith('provider')
   main.write_bytes(prime(d/'fixtures'/('free.elf' if isfoo else kind),b'$ORIGIN/libs'))
   main.chmod(0o755)
   foo.write_bytes(prime(d/'fixtures'/kind,b'$ORIGIN') if isfoo else provider('libfoo'))
   target=foo if isfoo else main
   for label,flags in [('source',None),('ordinary',[]),('force',['--force-rpath'])]:
    row=dict(tool=name,source=kind,step=label,input=sha(target))
    if flags is not None:
     p=stage/'out';r=invoke(d/name,*flags,'--set-rpath','$ORIGIN' if isfoo else '$ORIGIN/libs','--output',p,target);row['editor']=r
     if r[0]:results.append(row);break
     before=target.read_bytes();after=p.read_bytes();row['diffOffsets']=[i for i,(a,b) in enumerate(zip(before,after)) if a!=b] if len(before)==len(after) else None
     target.write_bytes(after);p.unlink()
    row['output']=sha(target)
    row['before']=guest(main);m=t/'moved';stage.rename(m);row['moved']=guest(m/'main')
    (m/'libs/libbar.so').rename(m/'held');row['withoutTransitive']=guest(m/'main');(m/'held').rename(m/'libs/libbar.so')
    (m/'libs/libfoo.so').rename(m/'held');row['withoutDirect']=guest(m/'main');(m/'held').rename(m/'libs/libfoo.so')
    m.rename(stage)
    if not isfoo and label=='ordinary':
     baseline=foo.read_bytes();foo.write_bytes(prime(d/'fixtures/provider.elf.prepared',b'$ORIGIN'));row['withTransitiveProviderPath']=guest(main);foo.write_bytes(baseline)
    results.append(row)
   shutil.rmtree(stage)
(d/'relocated.json').write_text(json.dumps(results,indent=2)+'\n')
for r in results:
 if r['tool']=='candidate':
  code=lambda k:r.get(k,[None])[0]
  assert code('before')==code('moved')==(127 if r['step']=='ordinary' and not r['source'].startswith('provider') else 46),r
  assert code('withoutDirect')==code('withoutTransitive')==127,r
  assert code('withTransitiveProviderPath') in (None,46),r
  assert r['step']=='source' or len(r['diffOffsets'])==1,r
