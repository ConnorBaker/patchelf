#!/usr/bin/env python3
"""Capture compiler-derived non-SDK source cones and actual warm reverse bindings."""
import argparse,gzip,hashlib,json,os,pathlib,subprocess
P=pathlib.Path
ap=argparse.ArgumentParser()
for x in ['lean','project','parent','out']:ap.add_argument('--'+x,type=P,required=True)
a=ap.parse_args();assert not a.out.exists();a.out.mkdir(parents=True)
root=a.project.resolve();old=a.parent.resolve();sdk=a.lean.resolve().parent.parent
roots=[root/'.lake/build/lib/lean',root/'.lake/packages/Cli/.lake/build/lib/lean']
env=dict(os.environ,LEAN_PATH=':'.join(map(str,roots)))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def cmd(xs):return subprocess.check_output(list(map(str,xs)),env=env,text=True)
def source_of(dep):
 for art,src in [(roots[0],root),(roots[1],root/'.lake/packages/Cli')]:
  if dep.is_relative_to(art):return src/dep.relative_to(art).with_suffix('.lean')
 raise AssertionError(str(dep))
def artifact_of(src):
 if src.is_relative_to(root/'.lake/packages/Cli'):return roots[1]/src.relative_to(root/'.lake/packages/Cli').with_suffix('.olean')
 return roots[0]/src.relative_to(root).with_suffix('.olean')
seen={}
def visit(src):
 k=str(src.relative_to(root));
 if k in seen:return k
 text=src.read_bytes();ls=text.splitlines();dep=artifact_of(src)
 rec={'source':k,'sha256':sha(src),'physical':len(ls),'nonblank':sum(bool(s.strip())for s in ls),'imports':[],'artifacts':{}}
 seen[k]=rec
 for line in cmd([a.lean,'--deps',src]).splitlines():
  f=P(line)
  if not f.is_absolute() or f.suffix!='.olean' or f.is_relative_to(sdk/'lib/lean'):continue
  rec['imports'].append(visit(source_of(f)))
 for s in ['', '.server','.private']:
  f=P(str(dep)+s)
  if f.exists():rec['artifacts'][str(f.relative_to(root))]=sha(f)
 for f in [dep.with_suffix('.ir'),dep.with_suffix('.trace')]:
  if f.exists():rec['artifacts'][str(f.relative_to(root))]=sha(f)
 return k
entry=visit(root/'Patchelf/Main.lean')
helpers={'Patchelf/Elf/VersionReference.lean','Patchelf/Elf/MappedDefinitions.lean'};changed=helpers|{'Patchelf/Elf/MappedRequirements.lean'}
def closure(k):
 s={k}
 for d in seen[k]['imports']:s|=closure(d)
 return s
fresh=[];same=[];bindings=0
for k,r in seen.items():
 deps=closure(k);bindings+=len(deps)-1
 affected=bool(deps&changed)
 if affected:
  trace=json.loads(artifact_of(root/k).with_suffix('.trace').read_text())
  assert any(str(root/k) in x.get('message','') for x in trace['log']),k
  fresh.append(k)
 else:
  assert sha(old/k)==r['sha256'],k
  for name,dig in r['artifacts'].items():assert sha(old/name)==dig,(k,name)
  same.append(k)
 for d in deps:
  for f,digest in seen[d]['artifacts'].items():assert sha(root/f)==digest,(k,d,f)
def stats(ks):return {'modules':len(ks),**{f:sum(seen[k][f] for k in ks)for f in ['physical','nonblank']}}
oldphysical=0;oldnonblank=0
for k in seen:
 if k in helpers:continue
 ls=(old/k).read_bytes().splitlines();oldphysical+=len(ls);oldnonblank+=sum(bool(x.strip())for x in ls)
report={'project_git':cmd(['git','-C',root,'rev-parse','HEAD']).strip(),'parent_git':cmd(['git','-C',old,'rev-parse','HEAD']).strip(),
 'entry':entry,'source_cost':stats(seen),'parent_same_module_set_without_helper':{'modules':len(seen)-len(helpers),'physical':oldphysical,'nonblank':oldnonblank},
 'fresh':fresh,'whole_source_artifact_identical':same,'actual_transitive_project_bindings':bindings,
 'records':seen,'limits':'warm source-reverse of established797e; all actual compiler deps incl meta; SDK excluded; not cold rebuild'}
with gzip.open(a.out/'bindings.json.gz','wt')as f:json.dump(report,f,indent=2,sort_keys=True)
(a.out/'summary.json').write_text(json.dumps({k:v for k,v in report.items()if k!='records'},indent=2,sort_keys=True)+'\n')
print((a.out/'summary.json').read_text())
