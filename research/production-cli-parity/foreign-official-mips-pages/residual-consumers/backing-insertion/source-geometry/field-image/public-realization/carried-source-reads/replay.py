"""Rebuild the proof-carrying public caller over the frozen public-realization prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / '.git').exists())
packet = here.parent.relative_to(repo)
pin = '25c699879'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--sdk', type=Path, required=True)
parser.add_argument('--prepared', type=Path, required=True)
args = parser.parse_args()
sdk = args.sdk.resolve()/'bin'
base = args.prepared.resolve()
dirs = [base/'public-guards', base/'terminal', base/'supply', base/'finish',
        base/'election', base, base/'impl', base/'lib', base/'base']
def original(file):
    return subprocess.check_output(['git','-C',repo,'show',f'{pin}:{packet/file}'])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
baseline = json.loads(gzip.decompress(original('bindings.json.gz')))
baseline.update(json.loads(gzip.decompress(original('bindings-file.json.gz'))))
changes = json.loads((here/'changed.json').read_text())

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = dict(os.environ, PATH=str(sdk)+':'+os.environ['PATH'],
               LEAN_PATH=os.pathsep.join(map(str,[work,*dirs])))
    def run(*cmd):
        return subprocess.check_output(cmd,cwd=work,env=env)
    # The retained imports are from the original verified closure. Check every
    # transitive project source, artifact, and recorded project edge in it.
    for mod, info in baseline.items():
        rel = Path(*mod.split('.'))
        if 'file' in info:
            src = subprocess.check_output(['git','-C',repo,'show',f"{pin}:{info['file']}"])
            if 'rewrite' in info:
                old,new = info['rewrite']
                src = src.replace(old.encode(),new.encode(),1)
        else:
            src = next(d/rel.with_suffix('.lean') for d in [base/'src',base/'lean',*dirs]
                       if (d/rel.with_suffix('.lean')).is_file()).read_bytes()
        assert hashlib.sha256(src).hexdigest()==info['source'],mod
        if info['artifact']:
            obj=next(d/rel.with_suffix('.olean') for d in dirs if (d/rel.with_suffix('.olean')).is_file())
            assert sha(obj)==info['artifact'],mod
        assert all(baseline[k]['artifact']==h for k,h in info['direct'].items()),mod

    for n in changes:
        if n.startswith('History') or n=='Equal':
            continue
        (work/(n+'.lean')).write_bytes(original(n+'.lean'))
    run('patch','-s','-p1','-i',here/'candidate.patch')
    # Historical algorithms share byte-identical Ready, observe, and reader
    # definitions. Preserve each old function body while avoiding duplicate globals.
    s = original('Applicable.lean').decode()
    before = s[s.index('def retainedAfterScrub'):s.index('structure Ready')]
    after = s[s.index('def ready (src'):]
    ns = 'Patchelf.Research.Growth'
    (work/'HistoryApplicable.lean').write_text(
        'import Applicable\nopen Patchelf Elf ClassView Fields Fields.Columns\nnamespace '+ns+'.History\n'+before+
        after.replace('end '+ns,'end '+ns+'.History'))
    names = ['Realize','PublicVersion','PublicRole','PublicFile']
    for name in names:
        s = original(name+'.lean').decode()
        for dep in names:
            s = s.replace('import '+dep+'\n','import History'+dep+'\n')
        s = s.replace('namespace '+ns+'\n','namespace '+ns+'.History\n')
        s = s.replace('end '+ns+'\n','end '+ns+'.History\n')
        s = s.replace('#print axioms '+ns+'.','#print axioms '+ns+'.History.')
        if name=='Realize':
            s = 'import HistoryApplicable\n'+s
        (work/('History'+name+'.lean')).write_text(s)
    shutil.copy2(here/'Equal.lean',work/'Equal.lean')
    for n, info in changes.items():
        source = work/(n+'.lean')
        assert sha(source)==info['source'],n
        deps = [Path(s) for s in run(sdk/'lean','--deps',source).decode().splitlines()]
        assert [[d.stem,sha(d)] for d in deps]==info['imports'],n
        run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        assert sha(work/(n+'.olean'))==info['olean'],n
    for n in ('Equal','PublicFile'):
        run(sdk/'leanchecker',n)

    cases = json.loads(original('results.json'))
    file_logs = json.loads(original('file-controls.json'))
    for fixture,expected in cases.items():
        original_file = base/fixture
        assert sha(original_file)==expected['sourceSha256'],fixture
        for driver in ('PublicCases','FileCases'):
            stem = work/(fixture+'.'+driver)
            stdout = run(sdk/'lean','-DwarningAsError=true','--run',driver+'.lean',
                         original_file,expected['case'],stem).decode().splitlines()
            assert stdout==(expected['stdout'] if driver=='PublicCases' else file_logs[fixture])
            for suffix, out in expected['outputs'].items():
                if driver=='FileCases' and expected['case']!='main':
                    continue
                f = Path(str(stem)+'.'+suffix)
                assert f.stat().st_size==out['bytes'] and sha(f)==out['sha256'],f
    print('Verified both all-input caller equalities, bindings, four source cases and every emitted file.')
