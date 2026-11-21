"""Audit the normal proof-only product against the retained d62 build and suite receipts."""
from pathlib import Path
import argparse,gzip,hashlib,json,re,subprocess,runpy,os,shutil
p=argparse.ArgumentParser()
for key in ['stage','repo','prior_build','prior_suite','prior_binary']:p.add_argument(key,type=Path)
a=p.parse_args();d=a.stage;src=d/'product/lean';lake=src/'.lake'
def sha(k):return hashlib.file_digest(k.open('rb'),'sha256').hexdigest()
def load(k):return json.loads(gzip.decompress(k.read_bytes()))
def git(*cmd):return subprocess.check_output(['git','-C',a.repo,*cmd])
def diff(x,y):
 assert set(x)==set(y)
 return {k:[x[k],y[k]] for k in x if x[k]!=y[k]}
b=load(d/'bindings.json.gz');old=load(a.prior_build);suite=load(a.prior_suite)
s='Patchelf.Elf.GrowEOF';key=s.replace('.','/');root='Patchelf'
assert b['parent']==old['source'] and b['cli']==old['cli'] and b['sdk']==old['sdk']
assert git('diff','--name-only',old['source'],b['source']).decode().splitlines()==['lean/Patchelf/Elf/GrowEOF.lean']
assert b['command']==old['command'] and b['native']==old['native']==suite['native']
with subprocess.Popen(['zstd','-q','-d','-c','--',a.prior_binary],stdout=subprocess.PIPE) as z,(lake/'build/bin/patchelf').open('rb') as native:
 while (chunk:=native.read(1048576)):assert z.stdout.read(len(chunk))==chunk
 assert not z.stdout.read(1)
assert z.returncode==0
base=lambda n:'.lake/build/lib/lean/'+n.replace('.','/')
reverse=sorted({s}|{n for n,m in b['setups'].items() if s in m['imports']})
delta={k:diff(old[k],b[k]) for k in ['sources','setups','artifacts','objects']}
assert not delta['objects'] and not delta['setups'] and set(delta['artifacts'])=={base(s)+'.olean',base(s)+'.olean.server'}
suffix=lambda x:'.'.join(x.name.split('.')[1:])
units={str(k.relative_to(src).with_suffix('')).replace('/','.'):k for k in [*src.glob('Patchelf/**/*.lean'),src/'Patchelf.lean',src/'AxiomCheck.lean',*src.glob('tests/*.lean')]}
deps={n:set(re.findall(r'^\s*(?:public\s+|meta\s+|all\s+)*import\s+(Patchelf(?:\.\w+)*)',k.read_text(),re.M)) for n,k in units.items()};reach={s}
while True:
 new=reach|{n for n,imp in deps.items() if imp&reach}
 if new==reach:break
 reach=new
extra=reach-set(reverse);assert extra=={'tests.GrowEOFStale','AxiomCheck','Patchelf.Elf.Tactic.SpliceSimprocTest'} and set(reverse)<=reach,(extra,set(reverse)-reach)
rows={}
for n in reverse:
 k=base(n); ir=src/(k+'.ir');obj=[v for v in b['objects'] if v.endswith('/'+n.replace('.','/')+'.c.o.export')]
 rows[n]=dict(setup=b['setups'][n]['sha'],ir=sha(ir),priorIR=old['artifacts'].get(k+'.ir'),object={v:b['objects'][v] for v in obj})
 assert rows[n]['priorIR'] in (None,rows[n]['ir'])
r=runpy.run_path(str(d/'run-parity.py'));manifest=suite['official'];files=r['original_fixtures'](d/'build/tests');assert files==manifest['initial_fixture_sha256']
harness={'runner':sha(d/'run-parity.py'),'trace':sha(d/'trace-cli.py'),'upstream':manifest['upstream'],'fixtureCount':len(files),'elfCount':len(suite['ELF'])};assert harness['runner']==suite['runner'] and harness['trace']==manifest['trace_script_sha256']
for case in manifest['cases']:
 name=case['name'];script='no-rpath-prebuild' if name in r['PREBUILT'] else name
 assert sha(d/'up/tests'/(script+'.sh'))==case['script_sha256']
assert sha(d/'up/tests/invalid-elf.sh')==suite['literalScriptSHA']
assert len(suite['officialStatus'])==74 and len(suite['local'])==81
tests=d/'local/lean/tests';assert {f.name:sha(f) for f in (tests/'cases').glob('*.sh')}==suite['localScripts']
harness['localRunner']=sha(tests/'run.sh');assert git('rev-parse',b['source']+':lean/tests')==git('rev-parse',old['source']+':lean/tests')
harness['hello']=sha(tests/'scratch/fixtures/hello');assert harness['hello']==suite['compiledHelloSHA']
for k,v in manifest['tools'].items():
 path=Path(shutil.which(k,path=str(d/'tools/completion-tools/prefix/bin')+':/usr/bin:/bin'));assert sha(path)==v
harness['officialTools']=manifest['tools']
previousProduct=load(d/'prior-product-local.gz');props=previousProduct['resourceSHA'].splitlines();resources={k:sha(file) for k,file in [('cpp',Path(props[1].split(maxsplit=1)[1])),('coreutils',Path(props[2].split(maxsplit=1)[1])),('qemu',d/'tools/usr/bin/qemu-x86_64-static')]}
assert list(resources.values())==[x.split()[0] for x in props[1:]];harness['localResources']=resources;assert harness['localRunner']==previousProduct['scriptSHA']
o=dict(source=b['source'],prior=old['source'],oldBuildSHA=sha(a.prior_build),oldSuiteSHA=sha(a.prior_suite),newBuildSHA=sha(d/'bindings.json.gz'),native=b['native'],identicalLinkCommand=True,defaultReverse=rows,sourceDependencyReverseBeyondDefault=sorted(extra),diff=delta,moduleCount=len(b['setups']),boundArtifacts=len(b['artifacts']),irCount=sum(x.endswith('.ir') for x in b['artifacts']),boundLinkInputs=len(b['objects']),setupImportBindings=b['bindingsCount'],allSuitePreconditionsRestored=harness,suitesExecuted=False,priorVerdicts=dict(upstream=suite['officialStatus'],local=suite['local'],property=suite['property']))
(d/'verification.json.gz').write_bytes(gzip.compress(json.dumps(o,indent=2,sort_keys=True).encode()+b'\n',mtime=0));print(len(reverse),len(rows),len(extra),o['irCount'],len([x for x in rows.values() if x['priorIR']]),len([x for x in rows.values() if x['object']]))
