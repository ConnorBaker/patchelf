from pathlib import Path
import json,hashlib,re,subprocess,gzip
w=Path(__file__).resolve().parent;l=w/'repo/lean';p=Path('/tmp/patchelf-soname-runpath-joint-RbAJd8ru/repo/lean');sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
load=lambda root:{j['name']:j for q in (root/'.lake/build/ir').rglob('*.setup.json') for j in [json.loads(q.read_text())]}
su=load(l);old=load(p);assert set(su)==set(old)|{'Patchelf.Elf.SharedProgramSchema'}
roots={'Patchelf.Elf.SharedProgramSchema','Patchelf.Elf.Encoder','Patchelf.Elf.ByteRoundtrip'}
fresh={n for n,j in su.items() if n in roots or roots.intersection(j['importArts'])}
mandatory=json.loads((w/'runtime-prebuild.json').read_text());assert fresh-set(mandatory['affected'])=={'Patchelf'};assert set(mandatory['affected'])-fresh=={'Patchelf.Elf.Tactic.SpliceSimprocTest'}
log=(w/'attempts/normal-build1.log').read_text()+(w/'attempts/normal-build2.log').read_text()
assert 'Build completed successfully (201 jobs).' in log
edges=[];records=[];retained=0;facets=[]
for n,j in sorted(su.items()):
 stem=Path(*n.split('.'));source=l/stem.with_suffix('.lean');trace=l/'.lake/build/lib/lean'/stem.with_suffix('.trace');tr=json.loads(trace.read_text())
 if n in fresh:
  assert re.search(r'Built '+re.escape(n)+r' \(',log),n
  assert str(source) in str(tr['log']),n
 else:
  assert sha(source)==sha(p/source.relative_to(l)),n
  assert tr['inputs']==json.loads((p/trace.relative_to(l)).read_text())['inputs'],n
  retained+=1
 for ext in ['.olean','.olean.server','.olean.private','.ir','.ilean','.c','.c.o.export','.c.o.noexport']:
  q=l/('.lake/build/ir' if ext.startswith('.c') else '.lake/build/lib/lean')/Path(str(stem)+ext)
  if not q.exists():continue
  if n not in fresh:assert sha(q)==sha(p/q.relative_to(l)),(n,ext)
  facets.append([n,ext,sha(q)])
 for dep,arts in j['importArts'].items():
  assert dep in su or dep.startswith('Cli.'),(n,dep)
  home=l/('.lake/packages/Cli/.lake/build/lib/lean' if dep.startswith('Cli.') else '.lake/build/lib/lean')
  for raw in arts:
   q=Path(raw);canonical=home/Path(*dep.split('.')[:-1])/q.name
   assert sha(q)==sha(canonical),(n,dep,q.name)
   if n in fresh:assert q==canonical,(n,dep,'fresh imported external path')
   if dep.startswith('Cli.'):assert sha(canonical)==sha(p/canonical.relative_to(l))
   edges.append([n,dep,q.name,sha(canonical)])
 records.append({'module':n,'source_sha256':sha(source),'source':str(source.relative_to(l)),'fresh':n in fresh,'trace_sha256':sha(trace),'setup_sha256':sha(l/'.lake/build/ir'/stem.with_suffix('.setup.json'))})
count=lambda paths:{'modules':len(paths),'physical':sum(len(q.read_text().splitlines()) for q in paths),'nonblank':sum(sum(bool(s.strip()) for s in q.read_text().splitlines()) for q in paths)}
cli=lambda ss:(set(ss['Patchelf.Main']['importArts'])&set(ss))|{'Patchelf.Main'}
counts={}
for key,root,ss in [('parent',p,old),('shared',l,su)]:
 tracked=subprocess.check_output(['git','-C',str(root),'ls-files','-z','*.lean']).decode().split('\0');paths=[root/q for q in tracked if q and (root/q).exists()]
 if key=='shared':paths.append(l/'Patchelf/Elf/SharedProgramSchema.lean')
 counts[key]={'whole_source':count(paths),'default_module_set':count([root/Path(*n.split('.')).with_suffix('.lean') for n in ss]),'actual_Main':count([root/Path(*n.split('.')).with_suffix('.lean') for n in cli(ss)])}
out={'status':'pass','parent':'f233c0b6','parent_receipt_sha256':sha(p.parent/'bindings.json') if (p.parent/'bindings.json').exists() else sha(Path('/tmp/patchelf-soname-runpath-joint-RbAJd8ru/bindings.json')),'default_modules':len(su),'fresh':sorted(fresh),'retained':retained,'bindings':len(edges),'facets':len(facets),'binary_sha256':sha(l/'.lake/build/bin/patchelf'),'counts':counts,'prebuild_census_correction':'static glob omitted umbrella Patchelf and included non-default SpliceSimprocTest; actual compiler imports/logs verify full selected reverse fresh','scope':'source-reverse warm build; not independent cold baseline'}
for name,data in [('binding-review.json',out),('compiler-records.json',records),('artifact-bindings.json',edges),('facets.json',facets)]:
 (w/name).write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(out,indent=2))
