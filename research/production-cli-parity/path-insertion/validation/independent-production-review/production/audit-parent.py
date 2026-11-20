from pathlib import Path
import json,hashlib
w=Path(__file__).parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();src=w/'source';m=json.load(open(w/'source-manifest.json'));bad=[]
for n,h in m['production_files'].items():assert sha(src/n)==h,n
cli=src/'lean/.lake/packages/Cli'
for n,h in m['Cli_files'].items():assert sha(cli/n)==h,n
records=[];comparisons=0;depcomparisons=0;setupRecovered=0;depmap={}
for rp in w.glob('records/*/record.json'):
 r=json.load(open(rp));assert r['exit']==0 and r['warning_free'] and sha(Path(r['source']))==r['source_sha256'];args=r['arguments'];setup=r.get('setup')
 if setup is None and '--setup'in args:
  sp=Path(args[args.index('--setup')+1]);setup=json.load(open(sp));(rp.parent/'setup-frozen-after-build.json').write_text(json.dumps(setup,indent=2)+'\n');setupRecovered+=1
 if setup:
  module=setup['name'];depmap[module]=list(setup.get('importArts',{}))
  for dep,paths in setup.get('importArts',{}).items():
   for s in paths:
    p=Path(s);assert p.is_file(),s;rel=str(p.relative_to(w));assert rel in r['available_project_artifacts'],(module,s,'missing prior binding');assert sha(p)==r['available_project_artifacts'][rel],(module,s,'changed binding');comparisons+=1
  for s,h in r.get('setup_artifacts',{}).items():assert sha(Path(s))==h;comparisons+=1
 for p,h in r['deps_artifacts'].items():assert sha(Path(p))==h;depcomparisons+=1
 records.append({'record':str(rp),'sha256':sha(rp),'source':r['source'],'module':setup['name'] if setup else None})
allart={str(p.relative_to(w)):sha(p) for root in [src/'lean/.lake/build',cli/'.lake/build'] for p in root.rglob('*') if p.is_file() and ('.olean' in p.name or p.suffix in ['.ir','.so','.a'] or p.name=='patchelf')};(w/'artifact-manifest.json').write_text(json.dumps(allart,indent=2)+'\n');(w/'parent-import-graph.json').write_text(json.dumps(depmap,indent=2)+'\n')
rootmodules=set(depmap);seen=set();stack=['Patchelf.Main','Patchelf']
while stack:
 n=stack.pop()
 if n in seen:continue
 seen.add(n);stack.extend(depmap.get(n,[]))
r={'status':'pass','production_commit':m['production_commit'],'Cli_commit':m['Cli_commit'],'compiler_records':len(records),'source_files_checked':len(m['production_files'])+len(m['Cli_files']),'actual_setup_artifact_comparisons':comparisons,'actual_deps_artifact_comparisons':depcomparisons,'project_modules':sorted(n for n in depmap if n.startswith('Patchelf')),'Cli_modules':sorted(n for n in depmap if n=='Cli' or n.startswith('Cli.')),'recovered_setup_documents':setupRecovered,'setup_recovery_scope':'The first logger epoch captured actual command --setup paths and all available olean/ir/server bytes before compilation; setup JSON itself was copied after whole frozen-source fresh build. Exact original available bindings checked. No stale artifact reuse.','artifact_manifest_sha256':sha(w/'artifact-manifest.json'),'records':records,'inherited_heartbeat_overrides':[{ 'file':str(p.relative_to(src)), 'lines':[(i,l) for i,l in enumerate(p.read_text().splitlines(),1) if 'set_option maxHeartbeats'in l or 'set_option maxRecDepth'in l]} for p in (src/'lean/Patchelf').rglob('*.lean') if 'set_option maxHeartbeats'in p.read_text() or 'set_option maxRecDepth'in p.read_text()]};(w/'parent-audit.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k not in ['records','project_modules','Cli_modules','inherited_heartbeat_overrides']}))
