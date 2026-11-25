"""Cold-build one splice, check the released proof registry and replay the versioned package."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import tarfile
import tempfile

from keep import ROOT, check as compare

HERE = Path(__file__).resolve().parent
PRIOR = ROOT / 'research/denotation/first-runpath'
RELEASE = '4533b4dbccd45caad9a0160486193bf38e8fc1ff'
SDK = runpy.run_path(str(PRIOR / 'joint/compatibility/check.py'))['SDK']


def cost(exe):
    editor = exe.parents[3]
    names = [line.split('/ir/')[1].removesuffix('.c.o.export"') + '.lean'
             for line in exe.with_suffix('.rsp').read_text().splitlines() if line.endswith('.c.o.export"')]
    result = {'sha256': hashlib.sha256(exe.read_bytes()).hexdigest(), 'bytes': exe.stat().st_size,
              'project_sources': names}
    linked = {editor / name for name in names}
    product = set((editor / 'Editor').rglob('*.lean')) | {editor / 'Main.lean'}
    proofs = editor / 'proofs'
    groups = {
        'ordinary': linked, 'product_proofs': product - linked,
        'proof_clients': set(proofs.glob('*.lean')) - {proofs / 'Audit.lean'},
        'cpp': [editor / 'Editor/output.cpp'], 'lake': [editor / 'lakefile.lean'],
        'proof_support': [proofs / n for n in ('Audit.lean', 'check', 'lakefile.toml', 'lake-manifest.json')],
    }
    for name, measure in [('lines', lambda data: len(data.splitlines())), ('source_bytes', len)]:
        result[name] = {key: sum(measure(p.read_bytes()) for p in files) for key, files in groups.items()}
        result[name]['total'] = sum(result[name].values())
    return result


def replay(variant):
    with tempfile.TemporaryDirectory(prefix='patchelf-shared-splice-') as scratch:
        work = Path(scratch)
        tree = subprocess.check_output(['git', '-C', ROOT, 'archive', RELEASE, 'editor'])
        with tarfile.open(fileobj=io.BytesIO(tree)) as tar:
            tar.extractall(work, filter='data')
        editor = work / 'editor'
        patch = HERE / ('splice.patch' if variant == 'pool-first' else 'table-first.patch')
        subprocess.run(['patch', '-s', '-p1', '-i', patch], cwd=editor, check=True)
        env = os.environ | {'PATH': str(SDK) + ':' + os.environ['PATH']}
        subprocess.run(['lake', 'build', 'patchelf'], cwd=editor, env=env, check=True)
        batteries = editor / 'proofs/.lake/packages/batteries'
        batteries.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(['git', 'clone', '--quiet', '--no-checkout', '--local',
                        ROOT / 'editor/proofs/.lake/packages/batteries', batteries], check=True)
        subprocess.run(['git', '-C', batteries, 'checkout', '--quiet',
                        '4af7237d146261353907b06a01b6f3fc06cfa067'], check=True)
        subprocess.run(['git', '-C', batteries, 'remote', 'set-url', 'origin',
                        'https://github.com/leanprover-community/batteries'], check=True)
        subprocess.run(['sh', 'proofs/check'], cwd=editor, env=env, check=True)
        exe = editor / '.lake/build/bin/patchelf'
        selected = ROOT / 'editor/.lake/build/bin/patchelf'
        actual = compare(selected, exe)
        witness = HERE / ('kept.json' if variant == 'pool-first' else 'kept-table-first.json')
        assert actual == json.loads(witness.read_text()), (witness, actual)
        if variant == 'table-first':
            import comparison as tests
            fixture = work / 'maintained'
            fixture.mkdir()
            tests.libraries(fixture)
            tests.prepend.check(tests.upstream(fixture), exe, fixture, tests.library, tests.run,
                                tests.readelf, tests.dynamic, tests.sections)
        measured = cost(exe)
        expected = json.loads((HERE / 'cost.json').read_text())[variant.replace('-', '_')]
        assert measured == expected, (expected, measured)
        print(json.dumps(measured, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('variant', choices=['pool-first', 'table-first'])
    replay(parser.parse_args().variant)
