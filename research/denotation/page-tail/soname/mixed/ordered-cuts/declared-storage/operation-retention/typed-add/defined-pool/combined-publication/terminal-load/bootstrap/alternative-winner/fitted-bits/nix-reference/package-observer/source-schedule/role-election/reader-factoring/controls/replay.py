"""Check both real ELF readers on the same byte arrays with the bound 4.29.1 VM."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROLES = HERE.parents[1]
REPO = next(p for p in HERE.parents if p.name == 'research').parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay(work, sdk, native, candidate):
    ledger = json.loads(gzip.decompress((ROLES / 'bindings.json.gz').read_bytes()))
    expected = json.loads((HERE / 'summary.json').read_bytes())
    assert digest((sdk / 'lean').read_bytes()) == ledger['sdk']
    assert digest(candidate.read_bytes()) == expected['candidateSource']
    reader = ledger['modules']['Patchelf.Elf.PathSymbolNames']
    assert reader['source'] == expected['pathSymbolNamesSource']
    assert reader['facets']['.olean'] == expected['pathSymbolNamesOlean']
    checked = set()

    def bind(module):
        if module in checked:
            return
        row = ledger['modules'][module]
        for imported in row['direct']:
            bind(imported)
        rel = Path(*module.split('.'))
        for ext, sha in row['facets'].items():
            f = (native / rel).with_suffix(ext)
            assert digest(f.read_bytes()) == sha
            link = (work / rel).with_suffix(ext)
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(f)
        checked.add(module)

    bind('Patchelf.Elf.PathSymbolNames')
    shutil.copyfile(candidate, work/'Candidate.lean')
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    subprocess.run([sdk/'lean', '-DwarningAsError=true', '-o', 'Candidate.olean',
                    'Candidate.lean'], cwd=work, env=env, check=True)
    assert digest((work/'Candidate.olean').read_bytes()) == expected['candidateOlean']
    files = runpy.run_path(str(ROLES.parent/'returned-file/replay.py'))['cases'](work)
    names = runpy.run_path(str(HERE/'scenarios.py'))['make'](work, REPO, files['separated'])
    assert {n:digest((work/n).read_bytes()) for n in names} == expected['sources']
    result = subprocess.run([sdk/'lean', '-DwarningAsError=true', '--run', HERE/'Controls.lean', *names],
                            cwd=work, env=env, capture_output=True, check=True)
    assert len(result.stdout) == expected['fullBytes']
    assert digest(result.stdout) == expected['fullSHA256']
    assert result.stderr == (HERE/'outcomes.txt').read_bytes()
    print(f"{len(names)} files × 3 modes, {len(result.stdout)} matched bytes, SHA256 {digest(result.stdout)}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk', type=Path)
    parser.add_argument('native', type=Path)
    parser.add_argument('--candidate', type=Path, default=HERE.parent/'Candidate.lean')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='reader-modes-') as tmp:
        replay(Path(tmp), args.sdk.resolve(), args.native.resolve(), args.candidate.resolve())
