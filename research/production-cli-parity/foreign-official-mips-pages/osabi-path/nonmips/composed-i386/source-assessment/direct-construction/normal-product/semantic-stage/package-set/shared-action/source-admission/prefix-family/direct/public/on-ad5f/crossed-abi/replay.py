"""Reconstruct crossed ABI proofs using the established source-family replay."""
import argparse
import gzip
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
joined = here.parent
original = joined.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--parent', type=Path)
args, remaining = parser.parse_known_args()

def load(file):
    return json.loads(gzip.decompress(file.read_bytes()))

fresh = {'PublicSites', 'PublicFamily', 'ElectImports', 'ElectPackage',
         'CrossedCommand', 'CrossedSource', 'CrossedCases'}
with tempfile.TemporaryDirectory(prefix='crossed-abi-manifest-') as tmp:
    work = Path(tmp)
    rows = load(here/'bindings.json.gz')
    routes = load(original/'routes.json.gz') | load(joined/'routes-delta.json.gz')
    for source in original.glob('*.lean'):
        shutil.copyfile(source, work/source.name)
    subprocess.run(['patch','--silent',work/'PublicSites.lean',here/'PublicSites.patch'],check=True)
    for source in here.glob('*.lean'):
        shutil.copyfile(source,work/source.name)
        routes[source.stem] = {'local':source.name}
    (work/'routes.json.gz').write_bytes(gzip.compress(json.dumps(routes).encode()))
    shutil.copyfile(here/'bindings.json.gz',work/'bindings.json.gz')
    shutil.copyfile(here/'cases.log',work/'cases.log')
    # The original replay has two named kernel roots and one named #eval driver.
    driver = (original/'replay.py').read_text().replace('PublicWidthCases','CrossedCases').replace(
        "'PublicFamily', 'WidthPublication'", "'CrossedCommand', 'CrossedSource'").replace(
        'nine controls','six controls')
    (work/'replay.py').write_text(driver)
    if args.parent:
        donor = work/'retained'
        donor.mkdir()
        for name, row in rows.items():
            if name in fresh:
                continue
            stem = Path(*name.split('.'))
            for ext in ('.lean','.olean',*row.get('facets',{})):
                file = stem.with_suffix(ext)
                (donor/file).parent.mkdir(exist_ok=True,parents=True)
                (donor/file).symlink_to((args.parent/file).resolve())
        remaining.extend(['--parent', str(donor)])
    subprocess.run([sys.executable,work/'replay.py',*remaining],check=True)
