from pathlib import Path
import gzip,sys,os,subprocess as sp,hashlib,json
d,w,sdk,repo=map(Path,sys.argv[1:]);f=d/'ordinary-fixtures'
def git(spec):return sp.check_output(['git','-C',repo.resolve(),'show',spec])
f.mkdir(exist_ok=True)
(f/'main.elf').write_bytes(git('2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386'))
(f/'libconsumer.so').write_bytes(gzip.decompress(git('72240042d:research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/on-d9e9/retained-names/imports/combined/native/unversioned/libconsumer.so.gz')))
gen=git('02a10c7b7:research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment/direct-construction/normal-product/semantic-stage/unversioned-dso/absent.py')
sp.run([sys.executable,'-c',gen],cwd=f,check=True)
driver=f/'Driver.lean';driver.write_text('import Patchelf.Main\n')

rows=[]
for n,t in [('main.elf','$ORIGIN/libs'),('absent.so','$ORIGIN/libs'),('libconsumer.so','.'),('libconsumer.so','$ORIGIN/libs')]:
 for force in (False,True):
  dest=f/(n+'-'+t[-1]+'-'+str(int(force))+'-candidate')
  dest.write_bytes(b'destination')
  stamp=dest.stat().st_mtime_ns
  x=sp.run([sdk/'lean','--run',driver,*(['--force-rpath'] if force else []),'--output',dest,'--set-rpath',t,f/n],env=dict(os.environ,LEAN_PATH=str(w)),capture_output=True)
  item=dict(file=n,text=t,force=force,source='candidate',status=x.returncode,size=dest.stat().st_size,sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),stderr=x.stderr.decode())
  if x.returncode:
   assert dest.read_bytes()==b'destination' and stamp==dest.stat().st_mtime_ns
  assert not x.stdout,(n,x.stdout)
  rows.append(item)
(d/'own-ordinary.json').write_text(json.dumps(rows,sort_keys=True,indent=2)+'\n')
assert rows==json.loads((Path(__file__).parent/'commands.json').read_text())
print([(r['file'],r['text'],r['force'],r['status'],r['size']) for r in rows])
