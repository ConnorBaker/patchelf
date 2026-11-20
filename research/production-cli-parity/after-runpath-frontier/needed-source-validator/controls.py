"""Run the proof-producing qualifier on shared, separated and conflicting pools."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for key in ('lean', 'build', 'production', 'fixtures', 'named', 'output'):
    p.add_argument('--' + key, required=True, type=Path)
a = p.parse_args()
prod = a.production.resolve() / 'lean/.lake'
paths = [a.build.resolve() / 'imports', prod / 'build/lib/lean',
         *sorted((prod / 'packages').glob('*/.lake/build/lib/lean'))]
env = {k:v for k,v in os.environ.items() if k in ('PATH','HOME','TMPDIR','LANG','LC_ALL')}
env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
main = Path(__file__).resolve().parent / 'NeededSourceAdmissionMain.lean'
rows = []
for filename, pairs, accepted in (
    ('original-consumer', ['libalpha.so','alpha.so'], True),
    ('split-consumer', ['libalpha.so','alpha.so'], True),
    ('divergent-consumer', ['libalpha.so','alpha.so','libzebra.so','zebra.so'], True),
    ('divergent-consumer', ['libalpha.so','alpha.so'], False),
    ('named-pool', ['libalpha.so','2.34'], False)):
    path = a.named if filename == 'named-pool' else a.fixtures / filename
    source_hash = hashlib.sha256(path.read_bytes()).hexdigest()
    res = subprocess.run([a.lean.resolve(), '--run', main, path.resolve(), *pairs],
                         text=True, capture_output=True, env=env)
    msg = (res.stdout + res.stderr).strip()
    assert (res.returncode == 0) == accepted,(filename,res.returncode,msg)
    assert hashlib.sha256(path.read_bytes()).hexdigest()==source_hash
    if filename == 'named-pool':
        assert 'source section or DYNAMIC resource' in msg and source_hash=='3814f529a6cf84c7a8d75afbed93fdbc922331cf8217d6a01e2b365aa328b5ea'
    rows.append(dict(input=filename, sha256=source_hash, request=pairs, exit=res.returncode, observation=msg))
a.output.write_text(json.dumps(rows,indent=2)+'\n')
