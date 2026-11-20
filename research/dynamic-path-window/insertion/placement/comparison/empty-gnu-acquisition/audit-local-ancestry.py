import json,gzip,pathlib,hashlib,subprocess,os
P=pathlib.Path('/tmp/patchelf-gnu-empty-independent-kpf5fbk_/repo/research/dynamic-path-window/insertion/placement/comparison')
D=pathlib.Path('/tmp/patchelf-gnu-acquisition-early-3nqs_dv9')
F=pathlib.Path('/tmp/patchelf-packaging-independent-etxkic8t')
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
old=json.loads(gzip.decompress((P/'empty-gnu-exports/public-lower-sources.json.gz').read_bytes()))
paths=json.loads((P/'empty-gnu-exports/public-source-paths.json').read_text())
parent=json.loads((P/'empty-gnu-acquisition/new-parent-artifacts.json').read_text())
selected={};checks=0
for n,a in parent.items():
 s=pathlib.Path(paths[n]);r=old[n]
 assert H(s)==r['source']==H(F/'sources'/(n+'.lean'))
 assert H(D/'imports'/(n+'.olean'))==a==r['artifact']==H(F/'imports'/(n+'.olean'))
 assert set(r['deps'])<=parent.keys(),(n,r['deps'])
 selected[n]=dict(source=str(s),source_sha256=H(s),artifact_sha256=a,deps=r['deps'],grade='whole-transitive-source-identical-to-independent-fixed420')
 checks+=1
fresh={}
for n in json.loads((P/'empty-gnu-acquisition/final-source-pins.json').read_text()):
 records=[p for p in D.glob(n+'-*/record.json') if json.loads(p.read_text()).get('status')=='pass']
 assert len(records)==1,(n,records)
 rp=records[0];r=json.loads(rp.read_text());s=pathlib.Path(r['snapshot'])
 assert H(s)==r['source_sha256']
 assert H(s.with_suffix('.olean'))==r['artifact_sha256']==H(D/'imports'/(n+'.olean'))
 for dep,a in r['imports'].items():
  assert dep in selected,(n,dep)
  assert a==selected[dep]['artifact_sha256'],(n,dep)
  checks+=1
 env={k:os.environ[k] for k in ['HOME','PATH'] if k in os.environ};env['LEAN_PATH']=str(D/'imports')
 cmd=['/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin/lake','env','lean','--deps',str(s)]
 result=subprocess.run(cmd,cwd='/home/connorbaker/Packages/mathlib4',env=env,capture_output=True,text=True)
 assert result.returncode==0,result.stderr
 deps=sorted({pathlib.Path(v).stem for v in result.stdout.splitlines() if pathlib.Path(v).parent==D/'imports'})
 assert set(deps)<=selected.keys(),(n,deps)
 selected[n]=dict(source=str(s),source_sha256=H(s),artifact_sha256=r['artifact_sha256'],deps=deps,record_sha256=H(rp),grade='fresh-default-warning-free-all-owned-standard',owned=r['owned_declarations'])
 fresh[n]=dict(record=str(rp),compiler_dependencies=result.stdout)
def cone(n):
 seen=set()
 def go(k):
  if k in seen:return
  seen.add(k)
  for d in selected[k]['deps']:go(d)
 go(n)
 files=[pathlib.Path(selected[k]['source']) for k in seen]
 return dict(files=len(files),physical=sum(len(p.read_text().splitlines()) for p in files),nonblank=sum(sum(bool(l.strip()) for l in p.read_text().splitlines()) for p in files),modules=sorted(seen))
report=dict(parent=45,fresh=5,fresh_owned=sum(selected[n]['owned'] for n in fresh),binding_comparisons=checks,mismatches=0,selected=selected,fresh_records=fresh,cones={n:cone(n) for n in ['SelectedHash','GNUEmptyAcquisition','GNUEmptyMain']})
(D/'ancestry.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['selected','fresh_records','cones']}))
print(json.dumps({k:{x:y for x,y in v.items() if x!='modules'} for k,v in report['cones'].items()}))
