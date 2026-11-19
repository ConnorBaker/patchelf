"""Verify an existing proof selection and assemble exact separately published source leaves."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ['low_sources', 'direct_sources', 'witness', 'imports', 'out']:
        parser.add_argument('--'+key.replace('_', '-'), type=Path, required=True)
    a=parser.parse_args()
    here=Path(__file__).resolve().parent
    with gzip.open(here/'artifact-pins.json.gz', 'rt') as f:
        pins=json.load(f)
    for name, expected in pins.items():
        assert digest(a.imports/(name+'.olean'))==expected, 'artifact mismatch: '+name
    wanted=json.loads((here/'source-audit.json').read_text())['new_sources']
    sources={}
    for name, facts in wanted.items():
        if name=='DirectSlotWitness':
            source=a.witness
        elif name.startswith('Direct'):
            source=a.direct_sources/(name+'.lean')
        else:
            source=a.low_sources/(name+'.lean')
        assert digest(source)==facts['source_sha256'], 'source mismatch: '+name
        sources[name]=source
    a.out.mkdir(parents=True, exist_ok=False)
    for name, source in sources.items():
        shutil.copy2(source,a.out/(name+'.lean'))
    print(a.out.resolve())


if __name__=='__main__':
    main()
