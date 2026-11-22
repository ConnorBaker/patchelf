"""Independently rebuild the three package file implications against the grouped source."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PUB = HERE.parent / 'publication'
ROOTS = ('SourceFile', 'CachePublication', 'SpellingFileSource')


def check(sdk, product, stage):
    stage.mkdir()
    build = runpy.run_path(str(PUB / 'rebind.py'))
    build['prepare'](product, stage)
    subprocess.run(['patch', '-s', '-p1', '-i', HERE / 'priority.patch'], cwd=stage, check=True)
    build['build'](sdk, stage, ROOTS)
    verify(sdk, product, stage)


def verify(sdk, product, stage):
    env = dict(os.environ, LEAN_PATH=str(stage), PATH=str(sdk) + ':' + os.environ['PATH'])
    audit = runpy.run_path(str(PUB / 'verify.py'))
    live = audit['manifest'](sdk, stage, product, env)
    baseline = json.load(gzip.open(PUB / 'bindings.json.gz'))['modules']
    delta = json.load(gzip.open(HERE / 'bindings-delta.json.gz'))['changed']
    configured = json.loads((HERE / 'lake-facets.json').read_text())
    assert set(live['modules']) == set(baseline)
    for mod, record in live['modules'].items():
        old = baseline[mod]
        expected = delta.get(mod, old)
        assert record['imports'] == old['imports'], mod
        for key in ('source', 'lines'):
            assert record[key] == expected[key], (mod, key)
        assert record['facets'] == configured.get(mod, expected['facets']), (mod, 'facets')
    print('fresh closure', live['counts'], flush=True)
    # The same source lemma links literal argv to the registered file action.
    shutil.copyfile(PUB / 'LiteralSpelling.lean', stage / 'LiteralSpelling.lean')
    subprocess.run([sdk / 'lean', '-j1', '-DwarningAsError=true', '-o', 'LiteralSpelling.olean',
                    'LiteralSpelling.lean'], cwd=stage, env=env, check=True)
    audit['files'](sdk, env, json.loads((PUB / 'files.json').read_text()))
    audit['previous'](sdk, product, env)
    shutil.copyfile(PUB / 'Audit.lean', stage / 'GroupAudit.lean')
    subprocess.run([sdk / 'lean', '-j1', '-DwarningAsError=true', '-o', 'GroupAudit.olean', 'GroupAudit.lean'],
                   cwd=stage, env=env, check=True)
    subprocess.run([sdk / 'leanchecker', '--fresh', 'GroupAudit'], cwd=stage, env=env, check=True)
    print('fresh group kernel passed', flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ('sdk', 'product', 'stage'):
        p.add_argument(arg, type=Path)
    a = p.parse_args()
    check(a.sdk.resolve(), a.product.resolve(), a.stage.resolve())
