"""Compile a single common proof graph and check its actual direct imports."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for name in ('repo', 'i386', 'mips', 'sdk-bin'):
    p.add_argument('--' + name, required=True, type=Path)
p.add_argument('--report', type=Path)
p.add_argument('--tmp-parent', type=Path, default=Path('/dev/shm'))
arg = p.parse_args()
here = Path(__file__).resolve().parent
metadata = json.loads((here / 'inputs.json').read_text())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def ledger(key):
    blob = subprocess.check_output(['git', '-C', arg.repo, 'show', metadata[key]])
    return json.loads(gzip.decompress(blob))
a, b = ledger('i386'), ledger('mips')
bindings = {}
sources = {}
for rows, donor in [(b, arg.mips), (a, arg.i386)]:
    for name, row in rows.items():
        stem = Path(*name.split('.'))
        facets = {'.lean': row['source'], **row['facets']}
        if 'artifact' in row:
            facets['.olean'] = row['artifact']
        for ext, expected in facets.items():
            file = donor / stem.with_suffix(ext)
            if not file.is_file() and rows is b and name in a and name not in metadata['homonyms']:
                file = arg.i386 / stem.with_suffix(ext)
            if digest(file) != expected:
                raise ValueError(f'input digest differs for {file}')
            sources[stem.with_suffix(ext)] = file
        bindings[name] = row
with tempfile.TemporaryDirectory(prefix='package-commands-', dir=arg.tmp_parent) as temp:
    work = Path(temp).resolve()
    for rel, file in sources.items():
        dst = work / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        try:
            os.link(file.resolve(), dst)
        except OSError:
            shutil.copyfile(file, dst)
    for file in (here / 'source').glob('*.lean'):
        dest = work / file.name
        dest.unlink(missing_ok=True)
        shutil.copyfile(file, dest)
    env = dict(os.environ, LEAN_PATH=str(work), PATH=f"{arg.sdk_bin.resolve()}:{os.environ['PATH']}")
    def run(cmd):
        result = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
        if result.returncode:
            raise RuntimeError(f"{cmd}\n{result.stdout}{result.stderr}")
        return result.stdout
    for name in metadata['compile']:
        (work / (name+'.olean')).unlink(missing_ok=True)
        run(['lean', '-DwarningAsError=true', '-o',name+'.olean',name+'.lean'])
    def read(name):
        source = work / Path(*name.split('.')).with_suffix('.lean')
        lines = source.read_text().splitlines()
        direct = {}
        for line in run(['lean','--deps',source.relative_to(work)]).splitlines():
            dep = Path(line)
            if dep.is_relative_to(work):
                direct['.'.join(dep.relative_to(work).with_suffix('').parts)] = digest(dep)
        return name, dict(source=digest(source), artifact=digest(source.with_suffix('.olean')), direct=direct,
                          facets={e:digest(source.with_suffix(e)) for e in ('.olean.private','.olean.server','.ir')
                                  if source.with_suffix(e).is_file()},physical=len(lines),nonblank=sum(bool(s.strip()) for s in lines))
    roots = sorted(set(bindings) | {'ModeLiteralRun','PackageCommands'})
    with ThreadPoolExecutor(max_workers=4) as pool:
        rows = dict(pool.map(read, roots))
    for name, row in rows.items():
        assert row['direct']=={dep:rows[dep]['artifact'] for dep in row['direct']}, name
    report = json.dumps(rows, sort_keys=True).encode()
    if arg.report:
        arg.report.write_bytes(gzip.compress(report,mtime=0))
    expected = here/'bindings.json.gz'
    if expected.is_file():
        assert json.loads(gzip.decompress(expected.read_bytes()))==rows
    run(['leanchecker','PackageCommands','GroupMain','Standalone','ModeLiteralRun','OrderPhase','LiteralArgs','FileIngress'])
    print(f'{len(rows)} modules; {sum(len(r["direct"]) for r in rows.values())} direct project imports; seven kernels passed')
