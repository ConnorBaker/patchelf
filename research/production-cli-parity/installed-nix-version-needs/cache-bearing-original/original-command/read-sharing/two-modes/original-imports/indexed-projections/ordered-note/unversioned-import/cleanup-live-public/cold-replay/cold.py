"""Cold source-only replay; no Lake, borrowed project facets, or private Git refs."""
import argparse,concurrent.futures as cf,gzip,hashlib,json,os,pathlib,subprocess,tarfile,tempfile,time
P=pathlib.Path; here=P(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('--repo',type=P,required=True);p.add_argument('--sdk',type=P,required=True);p.add_argument('--jobs',type=int,default=4);p.add_argument('--keep',type=P);p.add_argument('--report',type=P);a=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
filehash=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
a.repo=a.repo.resolve();a.sdk=a.sdk.resolve();auth=json.loads((here/'authority.json').read_text());pin=auth['pin'];prefix=auth['package']
def git(*args):return subprocess.check_output(['git','-C',str(a.repo),*args])
assert git('rev-parse',pin).decode().strip()==pin
reachable={x.split(b' ',1)[0].decode()for x in git('rev-list','--objects',pin).splitlines()}
graw=git('show',pin+':'+prefix+'/graph.json.gz');assert sha(graw)==auth['graph_sha256'];g=json.loads(gzip.decompress(graw))
assert len(g)==416 and all(g[n]['olean']==h for r in g.values()for n,h in r['direct'].items())
assert filehash(here/'missing-sources.tar.gz')==auth['missing_archive_sha256']
missing=json.loads((here/'missing-sources.json').read_text());assert set(missing)=={n for n,r in g.items()if r['blob']not in reachable}
assert all(missing[n]==g[n]for n in missing)
sdkpins=json.loads(gzip.decompress((here/'sdk.json.gz').read_bytes()));assert sha((here/'sdk.json.gz').read_bytes())==auth['sdk_manifest_sha256']
for rel,h in sdkpins.items():assert filehash(a.sdk/rel)==h,('SDK mismatch',rel)
version=subprocess.check_output([a.sdk/'bin/lean','--version'],text=True).strip();assert '4.29.1' in version and 'f72c35b3f637c8c6571d353742168ab66cc22c00' in version
start=time.time();tmp=None
if a.keep:w=a.keep.resolve();w.mkdir(exist_ok=False,parents=True)
else:tmp=tempfile.TemporaryDirectory(prefix='live-public-cold-',dir='/dev/shm');w=P(tmp.name)
for d in ['src','lib','logs','setup']:(w/d).mkdir()
report={'pin':pin,'sdk':version,'modules':{},'status':'RUNNING','work':str(w),'private_refs_required':False,'sources_from_selected_ancestry':len(g)-len(missing),'sources_from_packet':len(missing),'sdk_pinned_files':len(sdkpins),'scope':'all415 theorem modules plus actual driver from source; prebuilt pinned standard SDK only; no product native build'}
def save():
 report['seconds']=time.time()-start;(w/'report.json').write_text(json.dumps(report,indent=2)+'\n')
 if a.report:a.report.write_text(json.dumps(report,indent=2)+'\n')
env={k:v for k,v in os.environ.items()if k not in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LD_LIBRARY_PATH','DYLD_LIBRARY_PATH']}
env.update(LEAN_PATH=str(w/'lib'),LEAN_SRC_PATH=str(w/'src'),PATH=str(a.sdk/'bin')+':'+os.environ.get('PATH',''))
rel=lambda n:P(*n.split('.'))
with tarfile.open(here/'missing-sources.tar.gz','r:gz')as t:
 for n,r in g.items():
  b=t.extractfile(str(rel(n))+'.lean').read()if n in missing else git('cat-file','blob',r['blob']);assert sha(b)==r['source'],n
  f=w/'src'/rel(n).with_suffix('.lean');f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
(w/'version').write_bytes(git('show',pin+':version'))
# Source `module` declarations need their actual split public/private output facets.
def setup(n):
 s=(w/'src'/rel(n).with_suffix('.lean')).read_text()
 if not any(x.strip()=='module'for x in s.splitlines()):return []
 f=w/'setup'/(n+'.json');f.write_text(json.dumps(dict(name=n,package='Cli'if n.startswith('Cli.')else'patchelf',isModule=True,importArts={},plugins=[],dynlibs=[],options={})));return ['--setup',str(f)]
def run(cmd,**kw):return subprocess.run([str(x)for x in cmd],cwd=w/'src',env=env,check=True,**kw)
def build(n):
 local=rel(n).with_suffix('.lean');out=w/'lib'/rel(n).with_suffix('.olean');out.parent.mkdir(exist_ok=True,parents=True);flags=setup(n)
 deps=run([a.sdk/'bin/lean',*flags,'--deps',local],capture_output=True,text=True).stdout.splitlines();actual={};standard={}
 for d in map(P,deps):
  if d.is_relative_to(w/'lib'):actual['.'.join(d.relative_to(w/'lib').with_suffix('').parts)]=filehash(d)
  else:
   assert d.is_relative_to(a.sdk),('unapproved imported tier',n,str(d));k=str(d.relative_to(a.sdk));assert sdkpins[k]==filehash(d);standard[k]=sdkpins[k]
 assert set(actual)==set(g[n]['direct']),(n,actual,g[n]['direct'])
 with (w/'logs'/(n+'.log')).open('w')as log:run([a.sdk/'bin/lean',*flags,'-j1','-DwarningAsError=true','-o',out,local],stdout=log,stderr=subprocess.STDOUT)
 facets={f.name:filehash(f)for f in out.parent.glob(out.stem+'.*')if f.is_file()}
 return {'source':g[n]['source'],'direct':actual,'sdk_direct':standard,'facets':facets,'original_olean_equal':filehash(out)==g[n]['olean']if g[n]['olean']else None}
def auditSource():
 return 'import Lean\n'+''.join('import '+n+'\n'for n in sorted(g))+'''open Lean Elab Command
run_elab do
  let env ← getEnv
  let selected : List String := '''+repr(sorted(g)).replace("'",'"')+'''
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if selected.contains (env.header.moduleNames[idx]!.toString) then
        names := names.push name
  let (_, state) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  let bad := state.axioms.filter fun n => n != ``propext && n != ``Classical.choice && n != ``Quot.sound
  unless bad.isEmpty do throwError "nonstandard axioms: {bad}"
  logInfo m!"all-owned standard axioms PASS: {names.size}; union: {state.axioms}"
'''

waiting=set(g);done=set();active={};save()
try:
 with cf.ThreadPoolExecutor(max_workers=a.jobs)as pool:
  while waiting or active:
   for n in sorted(waiting):
    if len(active)<a.jobs and set(g[n]['direct'])<=done:waiting.remove(n);active[pool.submit(build,n)]=n
   assert active,('dependency cycle',waiting)
   for f in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
    n=active.pop(f);report['modules'][n]=f.result();done.add(n);print(len(done),n,flush=True)
   save()
 # Kernel replay imports only fresh facets and the SDK.
 with (w/'kernel.log').open('w')as f:run([a.sdk/'bin/leanchecker','LivePublication'],stdout=f,stderr=subprocess.STDOUT)
 # Legacy auditing intentionally loads .private globally (Lean processHeaderCore, level=.private).
 (w/'src/ColdAudit.lean').write_text(auditSource())
 with (w/'axioms.log').open('w')as f:run([a.sdk/'bin/lean','-j1','-DwarningAsError=true','ColdAudit.lean'],stdout=f,stderr=subprocess.STDOUT)
 audits=(w/'axioms.log').read_text().strip()
 assert filehash(here/'fixture.so.gz')==auth['fixture_gzip_sha256'];fixture=w/'fixture.so';fixture.write_bytes(gzip.decompress((here/'fixture.so.gz').read_bytes()));native=json.loads(git('show',pin+':'+prefix+'/native.json'));assert filehash(fixture)==native['input']
 for mode in ['plain','force']:
  q=run([a.sdk/'bin/lean','--run','PublicCases.lean',fixture,w,mode],capture_output=True);(w/(mode+'.log')).write_bytes(q.stdout+q.stderr);assert q.stdout==git('show',pin+':'+prefix+'/public-'+mode+'.log')
 for r in native['rows']:assert filehash(w/(r['mode']+'-'+r['tag']))==r['output']
 report.update(status='PASS',kernel='LivePublication',axioms=audits,literal_outputs=6,output_hashes=native['rows'],matching_original_oleans=sum(r['original_olean_equal']is True for r in report['modules'].values()),olean_comparison_count=415)
except BaseException as ex:
 report.update(status='FAIL',error=repr(ex));save();raise
save();print(json.dumps({k:v for k,v in report.items()if k!='modules'},indent=2))
if tmp:tmp.cleanup()
