"""Rebind the actual research reverse closure, including changes through production meta imports."""
import argparse, hashlib, json, os, re, shutil, subprocess
from functools import lru_cache
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for flag in ('old-production','new-production','parent','pins','lean','out'):
    parser.add_argument('--'+flag, type=Path, required=True)
p=parser.parse_args()
old, new = [x.resolve() for x in (p.old_production,p.new_production)]
parent=p.parent.resolve()
out=p.out.resolve(); out.mkdir(exist_ok=False,parents=True)
src=out/'sources'; obj=out/'imports'; src.mkdir(); obj.mkdir()
receipt=json.loads((parent/'receipt.json').read_text())
pins=json.loads(p.pins.read_text()); names=list(receipt['research'])
sdk=p.lean.resolve().parents[1]/'lib/lean'
@lru_cache(None)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def git(tree,*args):return subprocess.check_output(['git','-C',tree,*args],text=True).strip()
def execute(args,env,cwd):
    r=subprocess.run(args,env=env,cwd=cwd,capture_output=True,text=True)
    if r.returncode:raise RuntimeError((args,r.stdout,r.stderr))
    return r.stdout
def roots(repo,rdir):
    lake=repo/'lean/.lake'
    return [('research',rdir),('production',lake/'build/lib/lean'),*[(f'package/{a.name}',a/'.lake/build/lib/lean') for a in sorted((lake/'packages').iterdir()) if (a/'.lake/build/lib/lean').exists()],('sdk',sdk)]
def env(rs):
    e={k:v for k,v in os.environ.items() if k in ('HOME','PATH','TMPDIR','LANG','LC_ALL')}
    e['LEAN_PATH']=os.pathsep.join(str(r) for _,r in rs);return e
def facets(path):
    return {f.name.removeprefix(path.stem):digest(f) for f in (path,path.with_suffix('.olean.private'),path.with_suffix('.olean.server'),path.with_suffix('.ir')) if f.exists()}
for n in names:
    f=parent/'sources'/(n+'.lean')
    assert digest(f)==pins[n]['sha256']==receipt['research'][n]['source']
    assert digest(parent/'imports'/(n+'.olean'))==receipt['research'][n]['artifact']
    shutil.copy2(f,src/f.name)
audit=src/'Audit.lean';shutil.copy2(parent/'sources'/audit.name,audit)
refs=[git(repo,'rev-parse','HEAD') for repo in (old,new)]
assert refs[0].startswith('1d99b89') and refs[1].startswith('edf21a1')
assert all(not git(repo,'diff','HEAD','--','lean') for repo in (old,new))
def graph(repo):
    rs=roots(repo,parent/'imports');e=env(rs);memo={}
    def walk(k):
        if k in memo:return
        category,name=k.split(':',1)
        r=dict(rs)[category];artifact=r/(name+'.olean');source=None
        if category=='research':source=src/(name+'.lean')
        elif category=='production':source=repo/'lean'/(name+'.lean')
        elif category.startswith('package/'):
            source=repo/'lean/.lake/packages'/category.split('/')[1]/(name+'.lean')
            if not source.is_file(): raise RuntimeError(f'package source missing {source}')
        deps=[]
        if source is not None:
            for v in execute([p.lean,'--deps',source],e,src).splitlines():
                path=Path(v)
                c,base=next((a,b) for a,b in rs if path.is_relative_to(b))
                deps.append(c+':'+str(path.relative_to(base).with_suffix('')))
        memo[k]={'source':digest(source) if source else None,'facets':facets(artifact),'deps':deps}
        assert memo[k]['facets'],(k,artifact)
        for d in deps:walk(d)
    for n in names:walk('research:'+n)
    return memo
g,h=graph(old),graph(new)
oldbind=receipt['research']
for n in names:
    expected=oldbind[n]['direct_imports']
    for key,d in expected.items():
        t,path=key.split('/',1)
        if t in ('SDK','research','production','project'):
            tag={'SDK':'sdk','project':'research'}.get(t,t)+':'+path.removesuffix('.olean')
            assert g[tag]['facets']['.olean']==d,(n,tag)
deltas={k for k in g.keys()|h.keys() if g.get(k)!=h.get(k)}
@lru_cache(None)
def changed(k):return k in deltas or any(changed(x) for x in h[k]['deps'])
fresh=[n for n in names if changed('research:'+n)]
print('Rebuild:',fresh,'Reuse:',[n for n in names if n not in fresh],flush=True)
rs=roots(new,obj);e=env(rs)
for n in names:
    if n in fresh:
        execute([p.lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',obj/(n+'.olean'),n+'.lean'],e,src)
    else:
        original=parent/'imports'/(n+'.olean')
        for suffix in facets(original):
            f=original.with_suffix(suffix);shutil.copy2(f,obj/f.name)
    h['research:'+n]['facets']=facets(obj/(n+'.olean'))
(out/'ready').write_text('all imports built\n')
a=execute([p.lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','Audit.lean'],e,src)
(out/'audit.log').write_text(a)
axs={x.strip() for y in re.findall(r'depends on axioms: \[([^]]+)\]',a) for x in y.split(',')}
assert axs <= {'propext','Classical.choice','Quot.sound'}
owned={n:a.count('OWNED '+n+' ') for n in names}
assert all(owned[n]==oldbind[n]['owned'] for n in names)
record=dict(production_refs=refs,production_changes=git(new,'diff','--name-only',*refs,'--','lean').splitlines(),parent_receipt=digest(parent/'receipt.json'),pins=digest(p.pins),sdk=execute([p.lean,'--version'],e,src).strip(),fresh=fresh,reused=[n for n in names if n not in fresh],graph_delta=sorted(deltas),baseline=g,final=h,owned=owned,axioms=sorted(axs))
(out/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print('Audited',sum(owned.values()),flush=True)
