"""Replay the terminal-action and registered-observer laws over the frozen ordinary-first prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
MODULES = ['ContextLaws', 'RunProgress', 'WindowResult', 'ObservedRun']
ROOTS = ['RunProgress', 'ObservedRun']
PIN = 'bc8945df04228c9634a485d347ff8ab7c5059228'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def closure(rows, roots):
    seen = set()
    pending = roots.copy()
    while pending:
        n = pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(rows[n]['direct'])
    return seen

def check(sdk, prefix, stage):
    prior = json.loads((PARENT/'bindings.json').read_bytes())
    rows = (json.loads(gzip.decompress((PARENT.parents[1]/'bindings.json.gz').read_bytes()))['modules'] |
            json.loads((PARENT.parent/'verified.json').read_bytes())['bindings']['addedLeaves'] |
            prior['changedAndTest'])
    project = closure(rows, ['OrdinaryChoice', 'Apply'])
    for n in project:
        f = prefix.joinpath(*n.split('.'))
        for ext, h in rows[n]['facets'].items():
            assert digest(f.with_suffix(ext).read_bytes()) == h, (n, ext)
        if f.with_suffix('.lean').exists():
            assert digest(f.with_suffix('.lean').read_bytes()) == rows[n]['source'], (n, 'source')
    research = next(p for p in HERE.parents if p.name == 'research')
    repo = research.parent
    old = next(research.glob('**/fitted-bits/ordinary-source/FileContext.lean')).relative_to(repo)
    reference = sp.check_output(['git','-C',repo,'show',f'{PIN}:{old}'])
    cut = reference.split(b'theorem declined ', 1)
    assert len(cut) == 2
    (stage/'ContextLaws.lean').write_bytes(cut[0]+b'end EnrolledBootstrap\n')
    env = os.environ | {'PATH': str(sdk)+os.pathsep+os.environ['PATH'],
                         'LEAN_PATH': os.pathsep.join(map(str,[stage,prefix]))}
    for n in MODULES:
        f = stage/(n+'.lean')
        if n != 'ContextLaws':
            shutil.copyfile(HERE/f.name, f)
        sp.run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',f.name],
               cwd=stage,env=env,check=True)
        deps = sp.check_output([sdk/'lean','--deps',f.name],cwd=stage,env=env,text=True).splitlines()
        direct = sorted({'.'.join(Path(d).relative_to(q).with_suffix('').parts)
                         for q in (stage,prefix) for d in deps if Path(d).is_relative_to(q)})
        rows[n] = dict(direct=direct,physical=len(f.read_bytes().splitlines()),
                       source=digest(f.read_bytes()),facets={'.olean':digest(f.with_suffix('.olean').read_bytes())})
    for n in ROOTS:
        sp.run([sdk/'leanchecker','--fresh',n],cwd=stage,env=env,check=True)
    audit = stage/'Axioms.lean'
    audit.write_text('import ObservedRun\nimport Lean\nopen Lean Elab Command\nrun_elab do\n'
        '  let env ← getEnv\n  let mut count := 0\n'
        '  for (name,_) in env.constants.toList do\n'
        '    let some i := env.getModuleIdxFor? name | continue\n'
        '    if [`RunProgress,`ContextLaws,`WindowResult,`ObservedRun].contains env.header.moduleNames[i]! then\n'
        '      let axs ← Lean.collectAxioms name\n'
        '      unless axs.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{name}: {axs}"\n'
        '      count := count + 1\n  logInfo m!"std3 {count}"\n')
    audit_out = sp.check_output([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',audit.name],env=env,cwd=stage,text=True).strip()
    def cost(names):
        ns = closure(rows, names)
        return [len(ns),sum(rows[n]['physical'] for n in ns),sum(len(rows[n]['direct']) for n in ns)]
    return {'product': PIN, 'sdk':digest((sdk/'lean').read_bytes()), 'parentModules':len(project),
            'audited':audit_out, 'modules':{n:rows[n] for n in MODULES},
            'cost':{n:cost([n]) for n in ['RunProgress','ObservedRun','Run']} |
                   {'prior union':prior['cost']['union'],
                    'prior union + new':cost(['Patchelf.Main','Run','TypedRun','OrdinaryChoice','ObservedRun'])}}

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('sdk',type=Path)
    ap.add_argument('prefix',type=Path)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-run-progress-') as td:
        report = check(args.sdk.resolve(),args.prefix.resolve(),Path(td))
        assert report == json.loads((HERE/'verified.json').read_text())
        print(json.dumps(report['cost']))
