"""Replay the post-clean source interpretation in the reached cleanup build."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def replay(sdk, uppers, lower, source, report, whole=False):
    packet = here/'whole-objects' if whole else here
    control = 'CheckJoined' if whole else 'CheckClean'
    manifest = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
    if whole:
        manifest.update(json.loads((packet/'leaves.json').read_text()))
    expected = json.loads((packet/'case.json').read_text())
    assert digest(source) == expected['source']
    with tempfile.TemporaryDirectory(prefix='retention-74-') as tmp:
        work = Path(tmp)
        env = os.environ | dict(LEAN_PATH=os.pathsep.join(map(str,[work,*uppers,lower])),
                                PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        def run(*args):
            return subprocess.check_output(args,env=env,cwd=work,text=True)
        assert '4.29.1' in run(sdk/'lean','--version')
        order = []
        def visit(n):
            if n in order:return
            for d in manifest[n]['direct']:visit(d)
            order.append(n)
        visit(control)
        skipped = set(manifest)-set(order)
        assert skipped==({'CheckClean','CounterProbe'} if whole else set()),skipped
        resolutions = {}
        for n in order:
            entry = manifest[n]
            path = Path(*n.split('.')).with_suffix('.lean')
            if entry.get('source'):
                src = work/path
                shutil.copyfile(repo/entry['source'],src)
            else:
                src = next(p/path for p in [*uppers,lower] if (p/path).with_suffix('.olean').is_file())
            assert digest(src)==entry['sourceSHA'],n
            if entry.get('source'):
                run(sdk/'lean','-DwarningAsError=true','-o',src.with_suffix('.olean').name,src.name)
            deps = run(sdk/'lean','--deps',src).splitlines()
            actual = sorted(resolutions[Path(p)] for p in deps if not Path(p).is_relative_to(sdk.parent))
            assert actual==sorted(entry['direct']),n
            for ext,checksum in entry['facets'].items():
                assert digest(src.with_suffix(ext))==checksum,(n,ext)
            resolutions[src.with_suffix('.olean')]=n
        for n in ['CleanInput','CleanRelocations','CleanObject']+(['ExactObjects'] if whole else []):
            run(sdk/'leanchecker',n)
        shutil.copyfile(packet/'Audit.lean',work/'Audit.lean')
        assert run(sdk/'lean','-DwarningAsError=true','Audit.lean').strip()==expected['audit']
        observation = run(sdk/'lean','-DwarningAsError=true','--run',control+'.lean',source).strip()
        assert observation == expected['observed']
        altered = work/'field-object'
        run(sys.executable,here/'field-object.py',source,altered)
        assert digest(altered)==expected['alteredSource']
        counter = run(sdk/'lean','-DwarningAsError=true','--run',control+'.lean',altered,'--field-object').strip()
        assert counter==expected['alteredObserved']
        report.mkdir(parents=True,exist_ok=True)
        (report/('whole-retention.json' if whole else 'clean-retention.json')).write_text(json.dumps({'source':digest(source),'observed':observation,'altered':counter},indent=2)+'\n')
        print(observation,counter,sep='\n')

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('sdk',type=Path)
    a.add_argument('upper',help='source-bound research directories in search order, separated by the platform path separator')
    for n in ('lower','source','report'): a.add_argument(n,type=Path)
    a.add_argument('--whole',action='store_true',help='check all initial objects and the actual retainChanged')
    args=a.parse_args()
    replay(args.sdk.resolve(), [Path(x).resolve() for x in args.upper.split(os.pathsep)],
           args.lower.resolve(),args.source.resolve(),args.report.resolve(),args.whole)
