#!/usr/bin/env python3
"""Warm additive replay. Requires the source-consistent built role-aware parent."""
import argparse, gzip, hashlib, json, os, pathlib, re, subprocess
P=pathlib.Path
ap=argparse.ArgumentParser()
ap.add_argument('--lean',required=True,type=P)
ap.add_argument('--project',required=True,type=P,help='built parent lean/ directory')
ap.add_argument('--out',required=True,type=P)
a=ap.parse_args(); here=P(__file__).resolve().parent
assert not a.out.exists(), 'output must be fresh'
a.out.mkdir(parents=True); a.out=a.out.resolve(); a.project=a.project.resolve()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def stats(p):
 s=p.read_text().splitlines(); return {'physical':len(s),'nonblank':sum(bool(x.strip()) for x in s)}
roots=[a.out,a.project/'.lake/build/lib/lean',a.project/'.lake/packages/Cli/.lake/build/lib/lean']
env=dict(os.environ);env['LEAN_PATH']=':'.join(map(str,roots))
def run(args, log=None):
 p=subprocess.run([str(x) for x in args],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 if log: (a.out/log).write_text(p.stdout)
 assert p.returncode==0, (args,p.stdout[-2000:])
 return p.stdout
version=run([a.lean,'--version'])
assert '4.29.1' in version
# Resolve every actual compiler dependency, including public meta imports.
seen={}
def visit(source):
 source=source.resolve(); key=str(source)
 if key in seen: return key
 deps=run([a.lean,'--deps',source]).splitlines()
 rec={'source':key,'sha256':sha(source),**stats(source),'imports':[],'facets':{}}
 seen[key]=rec
 for line in deps:
  dep=P(line)
  if not dep.is_absolute() or not dep.suffix=='.olean': continue
  if dep.is_relative_to(a.lean.resolve().parent.parent/'lib/lean'): continue
  assert dep.exists(),str(dep)
  own=dep.is_relative_to(a.out)
  if own: src=here/(dep.stem+'.lean')
  elif dep.is_relative_to(a.project/'.lake/build/lib/lean'):
   src=a.project/dep.relative_to(a.project/'.lake/build/lib/lean').with_suffix('.lean')
  elif dep.is_relative_to(a.project/'.lake/packages/Cli/.lake/build/lib/lean'):
   src=a.project/'.lake/packages/Cli'/dep.relative_to(a.project/'.lake/packages/Cli/.lake/build/lib/lean').with_suffix('.lean')
  else: raise AssertionError(str(dep))
  assert src.exists(),str(src)
  rec['imports'].append(visit(src))
  for suffix in ['.olean','.olean.server','.olean.private','.ir']:
   facet=dep.with_suffix(suffix) if suffix in ['.olean','.ir'] else P(str(dep)+suffix[len('.olean'):])
   if facet.exists():rec['facets'][str(facet)]=sha(facet)
 return key
# Snapshot parent dependency facets before compiling any new source.
parent=visit(a.project/'Patchelf/Elf/ShrinkPath.lean')
parent_before=json.loads(json.dumps(seen))
for name in ['SemanticSearch','Controls']:
 run([a.lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','-R',here,'-o',a.out/(name+'.olean'),here/(name+'.lean')],name+'-build.log')
 visit(here/(name+'.lean'))
audit=run([a.lean,'-DwarningAsError=true','-DmaxHeartbeats=200000',here/'Audit.lean'],'audit.log')
assert 'sorryAx' not in audit
for values in re.findall(r'depends on axioms: \[([^]]*)\]',audit):
 assert set(filter(None,(x.strip() for x in values.split(',')))) <= {'propext','Classical.choice','Quot.sound'}
controls=run([a.lean,'--run',here/'Controls.lean'],'controls.log')
assert len(controls.splitlines())==13 and all(x.startswith('PASS ') for x in controls.splitlines())
for rec in seen.values():
 assert sha(P(rec['source']))==rec['sha256']
 for facet,digest in rec['facets'].items(): assert sha(P(facet))==digest,facet
# Charge only the actual transitive non-SDK closure of each named endpoint.
def cone(key):
 result=set()
 def go(k):
  if k in result:return
  result.add(k)
  for d in seen[k]['imports']:go(d)
 go(key)
 return {'modules':len(result),**{field:sum(seen[k][field] for k in result) for field in ['physical','nonblank']}}
report={'sdk':version.strip(),'parent_git':run(['git','-C',a.project,'rev-parse','HEAD']).strip(),
 'parent_source':parent,'parent_snapshot_modules':len(parent_before),'parent_facets_unchanged':True,
 'owned_declarations':audit.count('OWNED '),'controls':13,
 'source_costs':{name:cone(str((here/(name+'.lean')).resolve())) for name in ['SemanticSearch','Controls']},
 'source_counts':{name:stats(here/(name+'.lean')) for name in ['SemanticSearch','Controls','Audit']},
 'binding_facets':sum(len(r['facets']) for r in seen.values()),'records':seen,
 'scope':'actual generic selector in Except; actual selectRole; not a filesystem IO refinement'}
with gzip.open(a.out/'records.json.gz','wt') as f:json.dump(report,f,indent=2,sort_keys=True)
summary={k:v for k,v in report.items() if k!='records'}
(a.out/'result.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print(json.dumps(summary,indent=2))
