"""Recheck the enrolled SET structural alternative against a frozen f6ab69921 flat proof tier."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shlex
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
ORDER = ['Residual','Geometry','Shared','Commit','Routed','PublicCut','Effects','Driver','Compare','Winner']
OPTIONS = ['-DwarningAsError=true','-DmaxHeartbeats=200000']

def digest(bytes_):
    return hashlib.sha256(bytes_).hexdigest()

def check(sdk, base, work, casefiles=None):
    incumbent = json.load(gzip.open(PARENT/'bindings.json.gz'))
    project = incumbent['modules']
    sdk_pin = json.loads((PARENT.parent/'progress/verified.json').read_text())['sdk']
    assert digest((sdk/'lean').read_bytes()) == sdk_pin
    repo = next(p for p in HERE.parents if p.name=='research').parent
    for n,r in project.items():
        stem = base/n.replace('.','/')
        file = stem.with_suffix('.lean')
        if file.is_file():
            data = file.read_bytes()
        elif n.startswith('Cli.'):
            data=(repo/'lean/.lake/packages/Cli'/file.relative_to(base)).read_bytes()
        else:
            data=sp.check_output(['git','-C',repo,'show','15113183:lean/'+str(file.relative_to(base))])
        assert digest(data)==r['source'],n
        for ext,sha in r['facets'].items():
            assert digest(stem.with_suffix(ext).read_bytes())==sha,(n,ext)
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':os.pathsep.join(map(str,[work,base]))}
    for key in ['PATCHELF_DEBUG','LD_PRELOAD','LD_LIBRARY_PATH']:
        env.pop(key,None)
    flags=(base/'Patchelf/CLI/Flags.lean').read_text()
    for n,script,function in [('Routed','route','route'),('Driver','execute','driver')]:
        (work/(n+'.lean')).write_text(runpy.run_path(str(HERE/(script+'.py')))[function](flags))
    for n in ORDER:
        f=work/(n+'.lean')
        if not f.exists():shutil.copyfile(HERE/f.name,f)
        sp.run([sdk/'lean',*OPTIONS,'-o',n+'.olean',f.name],env=env,cwd=work,check=True)
    roots=['Effects','Driver']
    for n in roots:sp.run([sdk/'leanchecker','--fresh',n],env=env,cwd=work,check=True)
    new={}
    for n in ORDER:
        f=work/(n+'.lean')
        imports=sp.check_output([sdk/'lean','--deps',f.name],env=env,cwd=work,text=True).splitlines()
        deps=sorted({'.'.join(Path(i).relative_to(q).with_suffix('').parts) for i in imports
                     for q in (base,work) if Path(i).is_relative_to(q)})
        new[n]=dict(direct=deps,physical=len(f.read_bytes().splitlines()),
                    source=digest(f.read_bytes()),facets={'.olean':digest(f.with_suffix('.olean').read_bytes())})
    rows=project|new
    def cost(roots):
        seen=set();todo=list(roots)
        while todo:
            n=todo.pop()
            if n in seen:continue
            seen.add(n);todo.extend(rows[n]['direct'])
        return [len(seen),sum(rows[n]['physical'] for n in seen),sum(len(rows[n]['direct']) for n in seen)]
    # Compare and Winner both declare an interpreter main. Audit them independently.
    audits={}
    for root in ['Effects','Compare','Winner']:
        audit=work/'Audit.lean'
        audit.write_text('import '+root+'\nimport Lean\nopen Lean Elab Command\nrun_elab do\n'
            '  let env ← getEnv\n  let mut count := 0\n  for (name,_) in env.constants.toList do\n'
            '    let some i := env.getModuleIdxFor? name | continue\n'
            '    if ['+','.join('`'+n for n in ORDER)+'].contains env.header.moduleNames[i]! then\n'
            '      let axs ← Lean.collectAxioms name\n'
            '      unless axs.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{name}: {axs}"\n'
            '      count := count + 1\n  logInfo m!"std3 {count}"\n')
        audits[root]=sp.check_output([sdk/'lean',*OPTIONS,audit.name],env=env,cwd=work,text=True).strip()
    go=work/'go';go.write_text('#!/bin/sh\ncd '+shlex.quote(str(work))+'\nexport LEAN_PATH='+shlex.quote(env['LEAN_PATH'])+'\nexport PATH='+shlex.quote(env['PATH'])+'\nexec "$@"\n');go.chmod(0o755)
    old=runpy.run_path(str(PARENT.parent/'cases.py'))
    if casefiles is None:
        casefiles=work/'files'
        old['PARENT']['fixtures'](casefiles)
        sp.run(['ld','-s','-shared','--hash-style=gnu','-soname',old['PREFIX'],'-rpath',old['PREFIX']+':'+old['OLDPATH'],
                casefiles/'prefix.o','-o',casefiles/'prefix-glibc.so'],check=True)
    z=json.loads((old['PARENT']['SCHEDULE'].parent/'installed-provider.json').read_text())['results']['original']
    out=work/'outputs';out.mkdir()
    data,_=runpy.run_path(str(HERE/'cases.py'))['execute'](go,casefiles,out,Path(z['registered'])/'libz.so.1')
    assert data==json.loads((HERE/'matches.json').read_text())
    branches=runpy.run_path(str(HERE/'cases.py'))['routes'](go,casefiles,out,Path(z['registered'])/'libz.so.1')
    assert branches==json.loads((HERE/'routes.json').read_text())
    return dict(product='bc8945df04228c9634a485d347ff8ab7c5059228',enrollment='f6ab69921bdbdcc6042147c53a23483a98fb548d',sdk=sdk_pin,
                modules=new,audits=audits,cost={'baseline':incumbent['roots']['union'],
                'registered':cost(['Shared']),'cut':cost(['Effects']),'conservativeUnion':cost(list(project)+ORDER)})

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('sdk',type=Path);ap.add_argument('base',type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-cut-') as td:
        result=check(args.sdk.resolve(),args.base.resolve(),Path(td))
        assert result==json.loads((HERE/'verified.json').read_text())
        print(json.dumps(result['cost']))
