"""Replay against the 599b normal compiler ledger and its bound library."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import os
import shutil

here = Path(__file__).resolve().parent
freeze = '599b3eb9f277862141b622ebf01ae853291d749c'
parser = argparse.ArgumentParser()
for arg in ('repository', 'ledger', 'library', 'lean', 'out'):
    parser.add_argument('--' + arg, type=Path, required=True)
args = parser.parse_args()
repo, ledger, library, lean, out = (getattr(args, n).resolve() for n in ('repository','ledger','library','lean','out'))
out.mkdir(exist_ok=False)
env = {**os.environ, 'PATH': str(lean.parent) + os.pathsep + os.environ['PATH']}
with gzip.open(ledger) as f:
    manifest = json.load(f)
assert manifest['source'] == freeze
mods = manifest['modules']
def run(cmd, cwd, search, log, outtext=False):
    output = subprocess.run(cmd, cwd=cwd, env={**env, 'LEAN_PATH': os.pathsep.join(map(str,search))},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out/log).write_bytes(output.stdout)
    output.check_returncode()
    return output.stdout if outtext else None

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def module(n):
    return Path(*n.split('.'))

def original(n):
    p = module(n).with_suffix('.lean')
    raw = subprocess.check_output(['git', 'show', f'{freeze}:lean/{p}'], cwd=repo)
    assert hashlib.sha256(raw).hexdigest() == mods[n]['sourceSHA']
    return raw

def compile_target(root,n,overlay):
    p = module(n)
    info=mods[n]
    setup=dict(info['setup'])
    setup['importArts']={}
    for dep, paths in info['setup']['importArts'].items():
        resolved=[]
        for q in paths:
            rel=Path(q.split('/lib/lean/')[-1]); facet=str(rel)[len(str(module(dep))):]
            if dep in overlay:
                file=root/rel
            else:
                file=library/rel
                matches=[v for k,v in info['compilerBindings'][dep].items() if k.endswith('/lib/lean/'+str(rel))]
                assert len(matches)==1
                expected=matches[0]
                assert sha(file)==expected, (n,dep,facet)
            resolved.append(str(file))
        setup['importArts'][dep]=resolved
    setup_path=root/(n+'.json')
    setup_path.write_text(json.dumps(setup))
    dest=root/p.with_suffix('.lean');dest.parent.mkdir(parents=True,exist_ok=True)
    if not dest.exists(): dest.write_bytes(original(n))
    command=[lean,'--setup='+str(setup_path),'-DwarningAsError=true','-DmaxHeartbeats=200000',
             '-o',str(p.with_suffix('.olean'))]
    if n in ('Patchelf.Elf.Parser','Patchelf.Elf.Validate'):command += ['-c',n+'.c']
    command.append(str(p.with_suffix('.lean')))
    run(command,root,[root,library],root.name+'-'+n+'.log')

old=out/'old';old.mkdir()
for n in ('Patchelf.Elf.Parser','Patchelf.Elf.Validate'):
    compile_target(old,n,set())
    assert sha(old/(n+'.c'))==mods[n]['generatedC']

(out/'version').write_bytes(subprocess.check_output(['git','show',f'{freeze}:version'],cwd=repo))
new=out/'new';new.mkdir()
v='Patchelf.Elf.Validate';p=module(v).with_suffix('.lean')
(new/p).parent.mkdir(parents=True)
(new/p).write_bytes(original(v))
subprocess.run(['patch','-p2','--input='+str(here/'parsed-layout.patch')],cwd=new,check=True)
affected={v}
while True:
    more=affected|{n for n,m in mods.items() if set(m['direct'])&affected}
    if more==affected: break
    affected=more
built=set()
while built!=affected:
    ready=sorted(n for n in affected-built if not ((set(mods[n]['setup']['importArts']) & affected) -built))
    assert ready
    for n in ready:
        compile_target(new,n,built)
        built.add(n)

text=(new/p).read_text()
start=text.index('def validateLayoutWithSupport')
end=text.index('/-- Decidable loadability predicate', start)
(out/'Geo.lean').write_text('import Patchelf.Elf.Validate\nnamespace Patchelf.Elf.Geometry\n'+text[start:end]+'end Patchelf.Elf.Geometry\n')
for n in ('Geo','Exact','Bench','Diagnostics'):
    if n!='Geo':shutil.copy(here/(n+'.lean'),out)
    run([lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',n+'.lean'],
        out,[out,library],n+'.log')
run([lean.with_name('leanchecker'),'Exact'],out,[out,library],'kernel.log')
assert 'sorry' not in (out/'Exact.log').read_text()
summary={'source':freeze,'compiler':subprocess.check_output([lean,'--version'],text=True).strip(),
         'recompiled':sorted(built),'parsedValidatorSourceSHA':sha(new/p),
         'priorGeneratedC':mods[v]['generatedC'],'newGeneratedC':sha(new/(v+'.c'))}
(out/'verified.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary))
