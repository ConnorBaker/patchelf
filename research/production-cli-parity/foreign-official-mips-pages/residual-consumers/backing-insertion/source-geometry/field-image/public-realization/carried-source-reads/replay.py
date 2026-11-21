"""Rebuild the proof-carrying public caller over the frozen public-realization prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / '.git').exists())
packet = here.parent.relative_to(repo)
pin = '25c699879'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--sdk', type=Path, required=True)
parser.add_argument('--prepared', type=Path, required=True)
parser.add_argument('--public', type=Path, help='fresh historical public tier')
parser.add_argument('--base', type=Path, help='additional original product facets')
parser.add_argument('--join-rel', type=Path, help='source-bound e872 REL tier for the joined GrowthMeaning proof')
args = parser.parse_args()
sdk = args.sdk.resolve()/'bin'
base = args.prepared.resolve()
parent = args.public.resolve() if args.public else base/'public-guards'
rel = args.join_rel.resolve() if args.join_rel else None
joined = here.parent/'joined-meaning'
dirs = [parent, base/'terminal', base/'supply', base/'finish',
        base/'election', base, base/'impl', base/'lib', base/'base']
if args.base:
    dirs.append(args.base.resolve())
def original(file):
    if rel and file == 'PublicVersion.lean':
        return (rel/file).read_bytes()
    return subprocess.check_output(['git','-C',repo,'show',f'{pin}:{packet/file}'])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
baseline = json.loads(gzip.decompress(original('bindings.json.gz')))
baseline.update(json.loads(gzip.decompress(original('bindings-file.json.gz'))))
changes = json.loads(((joined if rel else here)/'changed.json').read_text())

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = dict(os.environ, PATH=str(sdk)+':'+os.environ['PATH'],
               LEAN_PATH=os.pathsep.join(map(str,[work,*([rel] if rel else []),*dirs])))
    def run(*cmd):
        return subprocess.check_output(cmd,cwd=work,env=env)
    # The retained imports are from the original verified closure. Check every
    # transitive project source, artifact, and recorded project edge in it.
    for mod, info in baseline.items():
        unit = Path(*mod.split('.'))
        if 'file' in info:
            src = subprocess.check_output(['git','-C',repo,'show',f"{pin}:{info['file']}"])
            if 'rewrite' in info:
                old,new = info['rewrite']
                src = src.replace(old.encode(),new.encode(),1)
        else:
            src = next(d/unit.with_suffix('.lean') for d in [base/'src',base/'lean',*dirs]
                       if (d/unit.with_suffix('.lean')).is_file()).read_bytes()
        assert hashlib.sha256(src).hexdigest()==info['source'],mod
        if info['artifact']:
            obj=next(d/unit.with_suffix('.olean') for d in dirs if (d/unit.with_suffix('.olean')).is_file())
            assert sha(obj)==info['artifact'],mod
        assert all(baseline[k]['artifact']==h for k,h in info['direct'].items()),mod

    for n in changes:
        if n.startswith('History') or n=='Equal':
            continue
        file = n+'.lean'
        if rel and n in ('MeaningCases','RelFileCases'):
            shutil.copyfile((joined if n=='MeaningCases' else rel)/file,work/file)
        else:
            (work/file).write_bytes(original(file))
    run('patch','-s','-p1','-i',here/'candidate.patch')
    if rel:
        run('patch','-s','-p1','-i',joined/'meaning.patch')
        predecessor = json.loads(gzip.decompress((here.parents[1]/'version-forward/rel-demand/bindings.json.gz').read_bytes()))
        for n, info in predecessor.items():
            path = rel/(n+'.olean')
            if path.exists():
                assert sha(path)==info['artifact'] and sha(path.with_suffix('.lean'))==info['source'],n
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
    for n in ('Equal','PublicFile',*(('MeaningCases',) if rel else ())):
        run(sdk/'leanchecker',n)

    cases = json.loads(original('results.json'))
    file_logs = json.loads(original('file-controls.json'))
    for fixture,expected in cases.items():
        original_file = base/fixture
        assert sha(original_file)==expected['sourceSha256'],fixture
        if rel and expected['case']!='main':
            continue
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
    if rel:
        receipt = json.loads((here.parents[1]/'version-forward/rel-demand/controls.json').read_text())
        request = work/'request'
        request.write_bytes(b'$ORIGIN/libss')
        for name in ('prepared','occupied','ordinal-2','ordinal-9'):
            if name.startswith('ordinal-'):
                src = work/name
                data = bytearray((base/'provider.elf.prepared').read_bytes())
                struct.pack_into('<I',data,0x4c4,256*int(name.split('-')[1])+3)
                src.write_bytes(data)
            else:
                src = base/('provider.elf.'+name)
            dst = work/('joined-'+name)
            log = run(sdk/'lean','--run','RelFileCases.lean',src,request,dst).decode().strip()
            assert [sha(src),sha(dst)]==receipt[name][:2] and log==receipt[name][-1]
        for name,offset,digest in (
            ('free',65612,'962978aaf2e3f8ce4933496695da84d450a5096bec0140efb29278b250188e8b'),
            ('occupied',131148,'e6db2213de160b8b5b6d1dc2bc7be509deb7d5e60445c403c19f2900b4306b50')):
            alt = work/('comment-'+name)
            run(sdk/'lean','--run','MeaningCases.lean',base/(name+'.elf'),alt)
            assert sha(alt)==digest
            original = (work/(name+'.elf.FileCases.X')).read_bytes()
            assert [i for i,(a,b) in enumerate(zip(original,alt.read_bytes(),strict=True)) if a!=b]==[offset]
        print("Verified REL predecessor equalities, six executable outputs, four provider outputs and two distinct meaning-preserving comment edits.")
    else:
        print('Verified both all-input caller equalities, bindings, four source cases and every emitted file.')
