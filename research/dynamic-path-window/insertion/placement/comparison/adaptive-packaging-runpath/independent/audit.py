import pathlib,json,hashlib,datetime
w=pathlib.Path(__file__).resolve().parent;d=json.loads((w/'owner-manifest.json').read_text());old=json.loads(pathlib.Path('/tmp/patchelf-packaging-independent-etxkic8t/source-freeze.json').read_text());m=d['modules'];sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest();changed={n for n,r in m.items() if n not in old or r['source_sha256']!=old[n]['source_sha256']};affected=set(changed)
while True:
 nxt=affected|{n for n,r in m.items() if set(r['dependencies'])&affected}
 if nxt==affected:break
 affected=nxt
assert affected==set(d['origins']);fresh={};retained={};bindings=0;edges=0
for n,r in m.items():
 assert sha(w/'sources'/(n+'.lean'))==r['source_sha256'];assert sha(r['artifact'])==r['artifact_sha256'];assert n not in affected or sorted(r['dependencies'])==sorted(d['compiler_dependencies'][n])
 if n not in affected:
  assert n in old and old[n]['source_sha256']==r['source_sha256'];assert sorted(old[n]['dependencies'])==sorted(r['dependencies']);assert sha(pathlib.Path('/tmp/patchelf-packaging-independent-etxkic8t/imports')/(n+'.olean'))==r['artifact_sha256'];retained[n]=r['artifact_sha256']
 else:
  p=pathlib.Path(d['origins'][n]['attempt'])/'record.json';assert sha(p)==d['origins'][n]['record_sha256'];rec=json.loads(p.read_text());assert rec['status']=='pass' and rec['compile_warning_free'];assert rec['source_sha256']==r['source_sha256']==sha(rec['snapshot']);assert rec['artifact_sha256']==r['artifact_sha256'];assert set(rec['axioms'])<={'propext','Classical.choice','Quot.sound'};fresh[n]=rec
for n,r in fresh.items():
 todo=list(m[n]['dependencies']);seen=set()
 while todo:
  dep=todo.pop()
  if dep in seen:continue
  seen.add(dep);bindings+=1;assert r['imports'][dep]==m[dep]['artifact_sha256'],(n,dep)
  if dep in fresh:
   edges+=1;assert fresh[dep]['utc']<r['utc'],('compileorder',n,dep,fresh[dep]['utc'],r['utc'])
  todo.extend(m[dep]['dependencies'])
result={'selected':len(m),'changed_sources_and_added':sorted(changed),'full_source_reverse':len(affected),'retained_source_transitive_identical':len(retained),'fresh_owned':sum(r['owned_declarations'] for r in fresh.values()),'actual_fresh_transitive_bindings':bindings,'actual_fresh_order_edges':edges,'mismatches':0,'retained':retained,'records':{n:{'record':d['origins'][n]['attempt']+'/record.json','source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],'utc':r['utc'],'owned':r['owned_declarations']} for n,r in fresh.items()}};(w/'ancestry-review.json').write_text(json.dumps(result,indent=2)+'\n');print({k:v for k,v in result.items() if k not in ['records','retained']})
