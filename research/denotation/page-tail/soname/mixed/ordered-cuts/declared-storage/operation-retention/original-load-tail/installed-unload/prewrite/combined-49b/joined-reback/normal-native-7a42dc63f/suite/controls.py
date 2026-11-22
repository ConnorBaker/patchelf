from paired import *
import tarfile,runpy,re,struct
src=g/'operation-retention';olde=src/'original-load-tail/installed-unload/prewrite/combined-49b/suite'
roles=olde/'strict-alternatives/case61-reback'; defined=src/'typed-add/defined-pool'
def run(a):return sp.run(a,capture_output=True)
def residual():
 old=olde/'strict-alternatives/request-residual'; reference=load(old/'results.json.gz')['reached']
 with tempfile.TemporaryDirectory() as td:
  vals=runpy.run_path(str(old/'replay.py'))['run'](ed,Path(td))
 actual=json.loads(json.dumps(vals));put('residual.json.gz',dict(actual=actual,matched=actual==reference))
def package():
 w=d/'force';w.mkdir();tar=defined/'subjects.tar.xz'; ref=load(defined/'results.json.gz');srcs={}
 with tarfile.open(tar) as tf:
  for member in tf:
   i,tag=member.name.split('/')
   if tag not in ['src','upstream','selected']: continue
   b=tf.extractfile(member).read();assert h(b)==ref['exactFiles'][member.name]
   f=w/(i+'-'+tag);f.write_bytes(b)
   if tag=='src':srcs[i]=str(f)
 m={}
 for i,f in srcs.items():
  dst=w/(i+'.public');dst.write_bytes(b'sent');p=run([ed,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',dst,f])
  v={'source':suite.digest(Path(f)),'rc':p.returncode,'stdout':p.stdout.decode(),'stderr':p.stderr.decode(),'output':suite.digest(dst),'VM':ref['exactFiles'][i+'/candidate']};m[i]=v
  if p.returncode:assert dst.read_bytes()==b'sent';dst.unlink()
 (w/'cases.json').write_text(json.dumps(srcs));shutil.copyfile(defined/'role-client.c',w/'role-client.c');put('force-package.json',m)
 sp.run([sys.executable,'-B',defined/'client.py',w],check=True);put('force-clients.json.gz',load(w/'clients.json'))
def localfirst():
 old=load(olde/'first-failures.json');res={}
 with tempfile.TemporaryDirectory() as tmp:
  for case,rec in old.items():
   src=Path(tmp)/'source';out=Path(tmp)/'out';src.write_bytes(gzip.decompress((olde/(case+'.elf.gz')).read_bytes()));assert suite.digest(src)==rec['source']
   args=rec['argv'].copy();args[-1]=str(src);args[args.index('--output')+1]=str(out);out.write_bytes(b'sentinel');t=out.stat().st_mtime_ns
   p=run([ed,*args]);res[case]={'rc':p.returncode,'stdout':p.stdout.decode(),'stderr':p.stderr.decode(),'sha':suite.digest(out),'source':suite.digest(src),'selected':rec['selected'],'e3ba':rec['candidate']}
   if p.returncode:assert out.read_bytes()==b'sentinel' and out.stat().st_mtime_ns==t
 put('old-first.json',res)
def case61():
 sys.path.insert(0,str(roles));from realize import image
 from unittest.mock import patch
 script=d/'61.sh';script.write_bytes(sp.check_output(['git','-C',r,'show',(d/'rev').read_text().strip()+':lean/tests/cases/61-cli-program-roles.sh']))
 # The first eight calls in the canonical checker are ordinary native edits with physical, Linux and glibc consumers.
 code=(roles/'controls.py').read_text().split('    # The same physical edit')[0]+'    return dict(oldMarker=mark,markerVA=va,spans=spans,cases=result)\n'
 mod={'__file__':str(roles/'controls.py')};exec(compile(code,'controls.py','exec'),mod);w=d/'case61';w.mkdir()
 rec=mod['cases'](w,script,ed,os.environ,None);put('case61.json.gz',rec)
 # A duplicate DYNAMIC still has two rows even if its advertised size is zero.
 b=gzip.decompress((olde/'61-cli-program-roles.elf.gz').read_bytes());elf=mod['roles'](script)(b);slot=elf.po+elf.which(0x6474e550)*56;row=elf.po+elf.which(2)*56
 out=w/'out';res={}
 for n in [elf.ph[elf.which(2)][5],192,0]:
  arr=bytearray(b);arr[slot:slot+56]=arr[row:row+56]
  for at in [row,slot]:struct.pack_into('<QQ',arr,at+32,n,n)
  f=w/'dupe';f.write_bytes(arr);out.write_bytes(b'sentinel');t=out.stat().st_mtime_ns;p=run([ed,'--add-needed','libc.so.6','--output',out,f])
  res[n]={'status':p.returncode,'stderr':p.stderr.decode(),'stdout':p.stdout.decode(),'unchanged':out.read_bytes()==b'sentinel' and out.stat().st_mtime_ns==t,'source':suite.digest(f)}
 put('case61-dupe.json',res)
if __name__=='__main__':globals()[sys.argv[1]]()
