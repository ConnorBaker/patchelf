import os,sys,json,hashlib,pathlib,subprocess,shutil,time,concurrent.futures
P=pathlib.Path
stage=P(sys.argv[1]).resolve()
cold=P(sys.argv[2]).resolve()
sdk=P(sys.argv[3]).resolve()
out=stage/'reverse'
out.mkdir(exist_ok=True)
lib=out/'lib';lib.mkdir(exist_ok=True)
source=out/'src';source.mkdir(exist_ok=True)
env={**os.environ,'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(lib)+':'+str(cold/'lib')}
table=json.loads((cold/'report.json').read_text())['modules']
changed={'LinkedPair','ProjectedRoles','SelectSchedules','SearchRoleJudge'}
new=['SourceCoordinate','CellDecision','PhysicalDecision']
sources={m:(stage if m in changed else cold/'src')/((m.replace('.','/'))+'.lean') for m in table}
sources.update({m:stage/(m+'.lean') for m in new})
deps={m:set(t['direct']) for m,t in table.items()}
deps.update(SourceCoordinate={'PathScalarRecords','CacheProjection'},CellDecision={'Patchelf.Elf.StoredNeeded'},PhysicalDecision={'SourceCoordinate','CellDecision'})
deps['LinkedPair'].add('SourceCoordinate');deps['ProjectedRoles'].add('SourceCoordinate');deps['SelectSchedules'].add('PhysicalDecision')
def closure(roots):
    a=set(roots); sz=-1
    while sz!=len(a):
      sz=len(a);a.update(d for m in list(a) for d in deps[m])
    return a
baseline=set(table)
sel=set(changed|set(new));sz=-1
while sz!=len(sel):
  sz=len(sel);sel.update(m for m,ds in deps.items() if ds&sel)
print('affected',len(sel),sorted(sel),flush=True)
for mod in ['CacheModeQualified','CacheModeUseful','PublicCases','LivePublication']:
 c=closure([mod]);print('cost',mod,len(c),sum(len(sources[m].read_bytes().splitlines()) for m in c),flush=True)
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
report={}
def job(m):
 rel=m.replace('.','/')
 dst=source/(rel+'.lean');dst.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(sources[m],dst)
 obj=lib/(rel+'.olean');obj.parent.mkdir(exist_ok=True,parents=True)
 direct={d:h((lib if d in sel else cold/'lib')/(d.replace('.','/')+'.olean')) for d in deps[m]}
 with (out/(m+'.log')).open('wb') as f:
  rc=subprocess.run([str(sdk/'lean'),'-DwarningAsError=true','-o',str(obj),rel+'.lean'],cwd=source,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
 if rc: raise ValueError((m,(out/(m+'.log')).read_text()[-1400:]))
 print('PASS',m,flush=True)
 return dict(source=h(dst),direct=direct,olean=h(obj))
pending=set(sel);active={}
with concurrent.futures.ThreadPoolExecutor(4) as exe:
 while pending or active:
  for m in sorted(pending):
   if not ((deps[m]&sel)-report.keys()):
    active[exe.submit(job,m)]=m;pending.remove(m)
  if not active: raise ValueError(pending)
  for j in concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED).done:
   report[active.pop(j)]=j.result()
   (out/'bindings.json').write_text(json.dumps(report,indent=1))
