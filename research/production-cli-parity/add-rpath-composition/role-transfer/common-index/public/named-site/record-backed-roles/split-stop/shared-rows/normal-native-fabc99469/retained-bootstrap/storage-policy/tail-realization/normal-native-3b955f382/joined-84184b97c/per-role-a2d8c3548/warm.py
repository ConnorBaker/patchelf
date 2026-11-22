from paired import *
import tarfile,io
pin=sys.argv[1];tree=d/'product';proj=tree/'lean';hdr=load(d/'source.json');par=hdr['source'];assert sp.check_output(['git','-C',r,'rev-parse',pin+'^'],text=True).strip()==par
def git(*args):return sp.check_output(['git','-C',r,*args])
old=load(d/'main.json.gz');assert h((d/'main.json.gz').read_bytes())=='ff431aab596472be29f920c917de23689ac1437acefd27e9d93bf35af8387424'
def verify(path,sha):assert suite.digest(path)==sha,path
for nm,v in old['modules'].items():
 leaf=Path(nm.replace('.','/'));base=proj if not nm.startswith('Cli.') else proj/'.lake/packages/Cli'
 verify(proj/v['source'],v['sourceSHA'])
 for ext,sha in v['facets'].items():verify((base/'.lake/build/lib/lean'/leaf).with_suffix(ext),sha)
 verify((base/'.lake/build/ir'/leaf).with_suffix('.setup.json'),v['setupSHA'])
for cat in ['files','objects']:
 for f,sha in old[cat].items():verify(proj/f,sha)
assert old['native']==suite.digest(ed)
dat=git('archive',pin,'lean','version');changes=[]
with tarfile.open(fileobj=io.BytesIO(dat)) as ar:
 for m in ar:
  if not m.isfile():continue
  p=tree/m.name;v=ar.extractfile(m).read()
  if not p.exists() or p.read_bytes()!=v:changes.append((p,v))
assert [str(f.relative_to(tree)) for f,_ in changes]==['lean/Patchelf/CLI/Flags.lean']
saved=d/'841';saved.mkdir()
for f in ['source.json','main.json.gz','bindings.py','rev','out','named.seconds','build.seconds','build.log']:
 (d/f).rename(saved/f)
(d/'out').mkdir()
ed.unlink()
changes[0][0].write_bytes(changes[0][1]);hdr.update(source=pin,archiveSource=pin,archiveSHA=h(dat),incrementalParent=par)
(d/'source.json').write_text(json.dumps(hdr,indent=1));(d/'rev').write_text(pin);(d/'bindings.py').write_text((saved/'bindings.py').read_text().replace('assert head=='+repr(par),'assert head=='+repr(pin)))
sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin';assert suite.digest(sdk/'lake')==hdr['sdk']['lakeSHA'] and suite.digest(sdk/'lean')==hdr['sdk']['leanSHA']
env=os.environ.copy();env.pop('LEAN_PATH',None);env.pop('LEAN_SRC_PATH',None);env['PATH']=str(sdk)+':'+env['PATH'];t=time.monotonic()
with (d/'build.log').open('w') as log:sp.run([sdk/'lake','build','patchelf'],cwd=proj,env=env,stdout=log,stderr=sp.STDOUT,check=True)
(d/'build.seconds').write_text(str(round(time.monotonic()-t,3)));os.link(proj/'.lake/build/bin/patchelf',ed)
sp.run([sys.executable,d/'bindings.py',d,'--repository',r],check=True)
