from pathlib import Path
import hashlib,json,os,runpy,shutil,subprocess,sys,tempfile
d,r=map(Path,sys.argv[1:])
fx=runpy.run_path(str(r/'research/production-cli-parity/dual-path-provider/replay.py'));h=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory() as td:
 w=Path(td);lib,soname=fx['build_package'](w);orig=lib.read_bytes();src=w/'source';src.write_bytes(orig)
 rel='/'.join(['more-directory-space']*13);text='$ORIGIN/'+rel;provider=w/rel/soname;provider.parent.mkdir(parents=True);shutil.copy2(w/'newpath'/soname,provider)
 rows={}
 for force in (False,True):
  a=rows[str(force)]={'input':h(orig),'requested':text}
  for ed in ('previous','candidate'):
   lib.write_bytes(b'SENTINEL');lib.chmod(0o755)
   p=subprocess.run([d/ed,*(['--force-rpath']if force else []),'--set-rpath',text,'--output',lib,src],capture_output=True)
   assert p.returncode==0 and src.read_bytes()==orig;p1=fx['paths'](lib.read_bytes());assert p1==[[15 if force else 29,text]]
   def run():
    g=subprocess.run(['./app'],cwd=w,env={'LC_ALL':'C','LD_DEBUG':'bindings'},capture_output=True)
    lines=[s.split('libfixture.so [0] to ',1)[1].split(' [0]')[0].replace(str(w),'$PKG') for s in g.stderr.decode().splitlines() if 'libfixture.so [0] to 'in s and "answer'" in s]
    return [g.returncode,lines]
   obs=run();assert obs==[42,['$PKG/'+rel+'/'+soname]]
   os.rename(provider,w/'disabled');missing=run();os.rename(w/'disabled',provider);assert missing==[127,[]]
   a[ed]={'size':lib.stat().st_size,'sha':h(lib.read_bytes()),'path':p1,'guest':obs,'withdrawn':missing,'stderr':p.stderr.decode()}
  assert a['previous']==a['candidate']
 (d/'growing-guest.json').write_text(json.dumps(rows,sort_keys=True,indent=2))
