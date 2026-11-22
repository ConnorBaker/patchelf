"""Re-elaborate the two alternatives on an authenticated enrolled flat tier."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('lean', type=Path)
p.add_argument('flat', type=Path)
args = p.parse_args()
lean, flat = args.lean.resolve(), args.flat.resolve()
modules = json.load(gzip.open(here.parent / 'bindings.json.gz'))['modules']
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for name, row in modules.items():
    stem = flat.joinpath(*name.split('.'))
    if stem.with_suffix('.lean').exists():
        assert sha(stem.with_suffix('.lean')) == row['source'], name
    else: assert name in {'Cli.Basic','Cli.Extensions','Patchelf.CLI','Patchelf.Log'}, name
    for suffix, digest in row['facets'].items():
        assert sha(stem.with_suffix(suffix)) == digest, (name, suffix)
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    files = d / 'files'
    runpy.run_path(str(here.parents[2] / 'replay.py'))['fixtures'](files)
    for tag in ['base', 'slim', 'dual']:
        w = d / tag
        w.mkdir()
        for name in ['Meaning','Exercise','Benchmark','PackagePrepared','SelectedPackage','PackageResult','Qualified']:
            shutil.copyfile(flat / (name+'.lean'), w / (name+'.lean'))
        env = dict(os.environ, LEAN_PATH=f'{w}:{flat}', PATH=f'{lean.parent}:'+os.environ['PATH'],
                   QUALIFIED=f'{files}/pkg/main.so|{w}/out|sampled|bare')
        def run(*cmd, output=False):
            return subprocess.run(cmd, cwd=w, env=env, check=True, text=True,
                                  stdout=subprocess.PIPE if output else None).stdout
        if tag != 'base':
            run('patch','-s','-p1','-i',here / (tag+'.patch'))
        frozen = (flat/'Meaning.lean').read_text()
        (w/'FrozenMeaning.lean').write_text(frozen.replace('namespace PackageSet','namespace FrozenSet').replace('end PackageSet','end FrozenSet'))
        run(lean,'-DwarningAsError=true','-o','FrozenMeaning.olean','FrozenMeaning.lean')
        run(lean,'-DwarningAsError=true','-o','Meaning.olean','-c','Meaning.c','Meaning.lean')
        for n in ['Exercise','Benchmark','PackagePrepared','SelectedPackage','PackageResult','Qualified']:
            run(lean,'-DwarningAsError=true','-o',n+'.olean',n+'.lean')
        for n in (['Laws','Relational'] if tag=='dual' else ['Laws']):
            shutil.copyfile(here/(n+'.lean'), w/(n+'.lean'))
            run(lean,'-DwarningAsError=true','-o',n+'.olean',n+'.lean')
            run(lean.parent/'leanchecker',n)
        run(lean.parent/'leanchecker','PackageResult')
        run(lean,'--run','Exercise.lean','both','offer',files/'pkg/main.so',w/'out','sampled','')
        assert sha(w/'out')=='f20a37d51b1293402e7dd686420276b53eab9a9434d75ee9189616c58fba12ba'
        assert run(lean,'--run','Exercise.lean','both','inspect',files/'pkg/main.so',w/'out','sampled','',output=True).strip() == 'Except.ok ()'
        shutil.copyfile(here/'Failures.lean',w/'Failures.lean')
        failures = run(lean,'--run','Failures.lean',files/'all32.so',output=True)
        assert failures == (here/'failures.log').read_text()
        assert (w/'Meaning.c').stat().st_size == {'base':19296,'slim':19296,'dual':29868}[tag]
        if tag=='slim': assert sha(w/'Meaning.c')==sha(d/'base/Meaning.c')
        print(tag, len((w/'Meaning.lean').read_text().splitlines()), (w/'Meaning.c').stat().st_size, flush=True)
