"""Compile the canonical VERNEED comparator on the frozen production artifacts."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

package = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for arg in ('lean','project','work'):
    parser.add_argument('--'+arg, type=Path, required=True)
parser.add_argument('--resume',action='store_true')
args=parser.parse_args()
lean, project, work = (p.resolve() for p in (args.lean,args.project,args.work))
prod=project/'.lake/build/lib/lean'
cli=project/'.lake/packages/Cli/.lake/build/lib/lean'
sdk=lean.parent.parent/'lib/lean'
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def git(*argv):return subprocess.check_output(['git',*argv],cwd=project).decode().strip()
parent='c49d2ae8d80fc98997c3c8bd7f715349225cf8c5'
assert git('rev-parse','HEAD')==parent and not git('diff','HEAD','--','.')
receipt=package/'records/parent-build.json'
if receipt.exists():assert json.loads(receipt.read_text())['source']==parent
work.mkdir(exist_ok=args.resume)
lib=work/'lib'
lib.mkdir(exist_ok=True)
env=dict(os.environ,PATH=str(lean.parent)+os.pathsep+os.environ['PATH'],
         LEAN_PATH=os.pathsep.join(map(str,(lib,prod,cli))))
def run(cmd):
    out=subprocess.run(cmd,cwd=package/'src',env=env,capture_output=True,text=True)
    if out.returncode:raise RuntimeError(str(cmd)+'\n'+out.stdout+out.stderr)
    return out.stdout+out.stderr
def digest(value):return hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()
def facets(base,module):
    return {suffix:sha(base/(module+suffix)) for suffix in ('.olean','.olean.private','.olean.server','.ir')
            if (base/(module+suffix)).is_file()}
sources={f.stem:f for f in (package/'src').glob('*.lean')}
order=['NeedWalk','NeedArray','NeedRecord','NeedLayout','NeedAux','NeedPayload','NeedApply','NeedAdapter','NeedPool','NeedNamed','NeedSource']
order=[m for m in order if m in sources]
assert set(order)==sources.keys()
ledger={}
sdks={}
records={}
if args.resume and (work/'ledger.json').exists():
    previous=json.loads((work/'ledger.json').read_text())
else:previous={}
def visit(m):
    if m in ledger:return
    for kind,base,directory in [('research',lib,package/'src'),('production',prod,project),
                                ('external',cli,project/'.lake/packages/Cli')]:
        f=directory/(m+'.lean')
        if f.exists():break
    else:raise ValueError(m)
    deps=[]; std=[]
    for line in run([lean,'--deps',f]).splitlines():
        dep=Path(line)
        if dep.is_relative_to(sdk):
            name=str(dep.relative_to(sdk));std.append(name)
            sdks[name]=sha(dep)
        else:
            root=next(x for x in (lib,prod,cli) if dep.is_relative_to(x))
            name=str(dep.relative_to(root).with_suffix(''));visit(name);deps.append(name)
    inp={'source':sha(f),'lean':sha(lean),'inputs':{k:records[k] for k in deps},'sdk':{k:sdks[k] for k in std}}
    if kind=='research':
        old=previous.get(m,{})
        if old.get('inputs')!=inp or old.get('facets')!=facets(lib,m):
            out=run([lean,'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',lib/(m+'.olean'),m+'.lean'])
            assert 'warning:' not in out and 'sorryAx' not in out,(m,out)
            (work/(m+'.log')).write_text(out)
    row={'kind':kind,'inputs':inp,'facets':facets(base,m),'deps':deps,'physical':len(f.read_bytes().splitlines()),
         'nonblank':sum(bool(x.strip()) for x in f.read_bytes().splitlines())}
    assert '.olean' in row['facets'],m
    records[m]=digest(row);ledger[m]=row
for m in order+['Patchelf/Elf/Adapter']:visit(m)
(work/'ledger.json').write_text(json.dumps(ledger,sort_keys=True,indent=2)+'\n')
def closure(root):
    seen=set()
    def add(m):
        if m in seen:return
        seen.add(m)
        for dep in ledger[m]['deps']:add(dep)
    add(root);return seen
def cost(keys):
    return dict(modules=len(keys),physical=sum(ledger[k]['physical'] for k in keys),
                nonblank=sum(ledger[k]['nonblank'] for k in keys),
                direct=sum(len(ledger[k]['deps']) for k in keys),
                transitive=sum(len(closure(k))-1 for k in keys))
kernel=''.join(run([lean.with_name('leanchecker'),'--verbose',m]) for m in order)
(work/'kernel.log').write_text(kernel)
if (package/'Audit.lean').exists():
    out=run([lean,'-DwarningAsError=true',package/'Audit.lean'])
    import re
    for group in re.findall(r'axioms: \[([^\]]*)\]',out):
        assert set(group.split(', '))<={'propext','Classical.choice','Quot.sound'},group
    assert 'sorry' not in out
    (work/'axioms.log').write_text(out)
summary={'parent':parent,'compiler':sha(lean),'checker':sha(lean.with_name('leanchecker')),'sdk':sdks,
         'roots':{r:cost(closure(r)) for r in order+['Patchelf/Elf/Adapter']},'union':cost(ledger),'ledger':digest(ledger)}
(work/'summary.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
pins=package/'records/summary.json'
if pins.exists():
    assert summary==json.loads(pins.read_text())
    assert ledger==json.loads(gzip.decompress((pins.parent/'bindings.json.gz').read_bytes()))
print(json.dumps(summary['roots'],sort_keys=True))
