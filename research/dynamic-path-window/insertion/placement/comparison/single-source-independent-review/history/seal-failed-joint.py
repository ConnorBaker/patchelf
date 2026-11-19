from pathlib import Path
import json,hashlib,re,subprocess,os
w=Path(__file__).parent;b=Path('/tmp/patchelf-newtext-final-review-m04lug67');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();m=json.load(open(w/'owner-map.json'));sel=json.load(open(b/'selection-retained.json'));arts=json.load(open(b/'all-artifacts.json'));records={}
for n in sel:assert sha(w/'imports'/(n+'.olean'))==arts[n]
for n in m['order']:
 r=json.load(open(next(w.glob(n+'-*/record.json'))));assert r['status']=='pass' and r['compile_warning_free'] and set(r['axioms'])<= {'propext','Quot.sound','Classical.choice'}
 assert r['source_sha256']==m['modules'][n]['source_sha256']==sha(w/'source'/(n+'.lean'))
 records[n]=r;arts[n]=sha(w/'imports'/(n+'.olean'));assert arts[n]==r['artifact_sha256']
 sel[n]={'source':str(w/'source'/(n+'.lean')),'sha256':r['source_sha256'],'imports':m['modules'][n]['imports']}
available=0;transitive=0
for n,r in records.items():
 for k,v in r['imports'].items():assert arts[k]==v,(n,k);available+=1
 def closure(x):
  got=set();stack=list(sel[x]['imports'])
  while stack:
   q=stack.pop()
   if q in sel and q not in got:got.add(q);stack.extend(sel[q]['imports'])
  return got
 for k in closure(n):assert r['imports'][k]==arts[k];transitive+=1
(w/'selection.json').write_text(json.dumps(sel,indent=2)+'\n');(w/'all-artifacts.json').write_text(json.dumps(arts,indent=2)+'\n')
def costs(ns):
 return {'modules':len(ns),'physical':sum(len(Path(sel[n]['source']).read_text().splitlines()) for n in ns),'nonblank':sum(sum(bool(l.strip()) for l in Path(sel[n]['source']).read_text().splitlines()) for n in ns)}
cones={n:costs(closure(n)|{n}) for n in ['SingleSourceMain','SingleSourceRetainedMain','SingleSourceProjection','SingleSourceRawMain','FullCompatibility','CertifiedNewTextMain','RetainedNewTextMain','RuntimeNewTextProjection']}
(w/'cost.json').write_text(json.dumps({'new13':costs(set(m['order'])),'new_modules':{n:costs({n}) for n in m['order']},'cones':cones},indent=2)+'\n')
groups=[m['order'][:4],['SingleSourceProjection','SingleSourceFrame','SingleSourceRetainedUseful','FullCompatibility']]
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','TMPDIR','LANG','LC_ALL','ELAN_HOME']};env['LEAN_PATH']=str(w/'imports');joint=[]
for i,g in enumerate(groups):
 p=w/('Joint'+str(i)+'.lean');p.write_text('\n'.join('import '+n for n in g)+'\n');cmd=['/tmp/patchelf-lean-toolchains/lean-4.36.0-rc2-linux_aarch64/bin/lake','env','lean','-DmaxHeartbeats=200000',str(p)];r=subprocess.run(cmd,cwd='/home/connorbaker/Packages/mathlib4',env=env,capture_output=True,text=True);(w/(p.stem+'.log')).write_text(r.stdout+r.stderr);assert r.returncode==0 and 'warning:' not in r.stdout+r.stderr;joint.append({'modules':g,'exit':r.returncode})
summary={'status':'pass','baseline':str(b),'selected':len(sel),'fresh':len(records),'owned':sum(r['owned_declarations'] for r in records.values()),'available_binding_comparisons':available,'actual_transitive_binding_comparisons':transitive,'joint':joint,'owner_map_sha256':sha(w/'owner-map.json')};(w/'audit-summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
