"""Rebuild the five balanced-source leaves against their authenticated parent."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
LEAVES = ['SlotSource', 'SwapRows', 'Cardinal', 'SlotEffect', 'SlotPublic']
CASES = ['add-needed-anchor.2', 'add-needed-anchor-stripped.2', 'ordinary.2',
         'different', 'short', 'blocked', 'marked-cache']

def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def load(file):
    return json.loads(gzip.decompress(file.read_bytes()))

def audit(lower, data):
    for name, row in data.items():
        prefix = lower / name.replace('.', '/')
        for ext, digest in {'.lean': row['source'], **row['facets']}.items():
            assert sha(prefix.with_suffix(ext)) == digest, (name,ext)
        assert all(data[k]['facets']['.olean'] == h for k,h in row['direct'].items())

def compile_rows(work, lower, sdk, data):
    env = dict(os.environ, LEAN_PATH=f'{work}:{lower}', PATH=f"{sdk}:{os.environ['PATH']}")
    def run(cmd):
        return subprocess.check_output(cmd, cwd=work, env=env, text=True)
    for name in LEAVES:
        src = work / (name+'.lean')
        print(run([sdk/'lean', '-DwarningAsError=true', '-o',name+'.olean',src.name]),end='')
        deps = {}
        for line in run([sdk/'lean','--deps',src.name]).splitlines():
            resolved = Path(line).resolve()
            for base in (work, lower):
                if resolved.is_relative_to(base):
                    key = '.'.join(resolved.relative_to(base).with_suffix('').parts)
                    assert data[key]['facets']['.olean'] == sha(resolved)
                    deps[key] = sha(resolved)
                    break
        lines = src.read_text().splitlines()
        data[name] = dict(direct=deps, physical=len(lines), nonblank=sum(bool(l.strip()) for l in lines),
                          source=sha(src), facets={'.olean':sha(src.with_suffix('.olean'))})
    print(run([sdk/'leanchecker', 'SlotPublic']),end='')
    return run

if __name__ == '__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('--lower',type=Path,required=True)
    arg.add_argument('--sdk',type=Path,required=True,help='Lean 4.29.1 bin directory')
    a=arg.parse_args()
    with tempfile.TemporaryDirectory(prefix='balanced-source-') as tmp:
        w=Path(tmp); lower=a.lower.resolve(); sdk=a.sdk.resolve()
        data=load(ROOT.parent/'combo-public.gz'); audit(lower,data)
        for name in LEAVES+['BalancedCases']:
            shutil.copyfile(ROOT/(name+'.lean'), w/(name+'.lean'))
        run=compile_rows(w,lower,sdk,data)
        assert data == load(ROOT/'bindings.json.gz')
        archive=ROOT.parents[3]/'cross-operations/direct-original/inputs.tar.gz'
        with tarfile.open(archive) as ar:
            for name in CASES:
                (w/name).write_bytes(ar.extractfile(name).read())
        result=run([sdk/'lean','--run','BalancedCases.lean',*CASES])
        assert result == (ROOT/'cases.log').read_text(), result
        assert {f.name.removesuffix('.actual'):sha(f) for f in w.glob('*.actual')} == json.loads((ROOT/'outputs.json').read_text())
        print(result,end='')
