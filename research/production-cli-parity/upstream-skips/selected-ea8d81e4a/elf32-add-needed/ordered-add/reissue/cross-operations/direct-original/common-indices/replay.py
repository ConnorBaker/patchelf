"""Rebuild affected Lean modules from the original source-bound tier; run the real main."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
from graphlib import TopologicalSorter

packet = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo', type=Path, required=True)
p.add_argument('--lower', type=Path, required=True)
p.add_argument('--lean', type=Path, required=True)
p.add_argument('--policy', choices=['sole', 'suffix'], default='sole')
a = p.parse_args()
repo, lower, lean = a.repo.resolve(), a.lower.resolve(), a.lean.resolve()
stem = 'research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/'
pref = stem + 'reissue/cross-operations/direct-original/index-preference/'
registered = stem + 'registered-batch/native-ceeccc32/'
def blob(rev, path):
    return subprocess.check_output(['git', '-C', repo, 'show', rev + ':' + path])
def digest(b):
    return hashlib.sha256(b).hexdigest()
def archive(rev, path, cwd, names):
    with tarfile.open(fileobj=io.BytesIO(blob(rev, path)), mode='r:gz') as arc:
        for name in names:
            (cwd / name.split('/')[-1]).write_bytes(arc.extractfile(name).read())
inventory = json.loads(gzip.decompress(blob('309d0736', pref + 'new.gz')))
rev = {'sole':'9b239346fe1630466766a240c97548b6f236942c',
       'suffix':'b69ced876aec4991ddc7985786fea432c570b73e'}[a.policy]
affected = set()
receipt = json.loads((packet / 'receipt.json').read_bytes())
with tempfile.TemporaryDirectory() as t:
    temp = Path(t)
    tier = temp / 'lib'
    tier.mkdir()
    (temp / 'version').write_bytes(blob('309d0736', pref + 'version'))
    env = dict(os.environ, LEAN_PATH=str(tier))
    def run(args, cwd=tier):
        return subprocess.run([lean,'-j1','-DmaxHeartbeats=200000','-DwarningAsError=true',*args],
                              cwd=cwd, env=env, check=True)
    for module in TopologicalSorter({m:r['direct'] for m,r in inventory.items()}).static_order():
        record = inventory[module]
        name = Path(*module.split('.'))
        source = name.with_suffix('.lean')
        for suffix, expected in {'.lean': record['source'], **record['facets']}.items():
            path = name.with_suffix(suffix)
            contents = (lower / path).read_bytes()
            assert digest(contents) == expected, path
            (tier / path).parent.mkdir(parents=True, exist_ok=True)
            (tier / path).write_bytes(contents)
        original = (tier / source).read_bytes()
        current = blob(rev, 'lean/'+str(source)) if module.startswith('Patchelf') else original
        if original != current or affected.intersection(record['direct']):
            affected.add(module)
            (tier / source).write_bytes(current)
            for suffix in record['facets']:
                (tier / name.with_suffix(suffix)).unlink()
            run(['-o', name.with_suffix('.olean'), source])
    print('Source reverse', sorted(affected), flush=True)
    run([packet/'ChoiceProof.lean'])
    archive('309d0736', pref+'inputs-outputs.tar.gz', temp, ['witnessed','witnessed-plain'])
    subprocess.run(['python3', packet/'split.py'], cwd=temp, check=True)
    archive('309d0736', pref.removesuffix('index-preference/')+'inputs.tar.gz',temp,['short'])
    (temp/'short').rename(temp/'short-local')
    existing = subprocess.check_output([lean,'--run',packet/'Existing.lean','short-local','witnessed.split'], cwd=temp,env=env)
    assert existing == (packet/'existing.log').read_bytes()
    (temp/'Main.lean').write_text('import Patchelf.Main\n')
    def command(argv, src, expected=None):
        out = temp/'out'
        out.write_bytes(b'SENTINEL!')
        r = subprocess.run([lean,'--run','Main.lean',*argv,'--output',out,src],
                           cwd=temp,env=env,capture_output=True)
        if expected is None:
            assert r.returncode == 1 and out.read_bytes() == b'SENTINEL!', (src,r)
        else:
            assert r.returncode == 0 and digest(out.read_bytes()) == expected, (src,r)
    for name, row in receipt['files'].items():
        if name == 'short-local':
            continue
        assert digest((temp/name).read_bytes()) == row['source']
        command(['--replace-needed','libbar.so','libfoo.so'],name,row.get('sole',{}).get('sha'))
    cases = json.loads(blob('b7fcc6ba2', registered+'grouped-candidate.json'))
    archive('b7fcc6ba2', registered+'grouped-inputs.tar.gz',temp,
            sorted({'data/'+case['fixture'] for case in cases}))
    for case in cases:
        command(case['argv'],case['fixture'],case['sha256'])
    if a.policy == 'suffix':
        for name, result in receipt['suffix2'].items():
            command(['--replace-needed','libfoo.so','foo.so'],name,result)
    print(f'{a.policy}: 4 positive, 1 refusal/sentinel, {len(cases)} held results; suffix checks as applicable.')
