#!/usr/bin/env python3
"""Apply a source-pinned ordinary-placement comparison to an extracted final source bundle."""
import argparse
import hashlib
import json
import shutil
from pathlib import Path
from tempfile import mkdtemp

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('parent_bundle', type=Path)
    parser.add_argument('output_parent', type=Path)
    args = parser.parse_args()
    authority = Path(__file__).resolve().parent
    release = json.loads((authority/'transition.json').read_text())
    old = args.parent_bundle.resolve()
    path = old/'manifest.json'
    manifest = json.loads(path.read_text())
    assert sha(path) == release['parent_manifest_sha256'], 'wrong parent source authority'
    # Check the whole extracted baseline before placing any changed source in the new tree.
    for name, item in manifest['modules'].items():
        assert sha(old/item['file']) == item['sha256'], f'parent source differs: {name}'
    out = Path(mkdtemp(prefix='placement-', dir=args.output_parent.resolve()))/'bundle'
    shutil.copytree(old, out)
    for name, change in release['changed_sources'].items():
        info = manifest['modules'][name]
        assert info['sha256'] == change['old_sha256'], f'wrong previous module: {name}'
        candidate = authority/'sources'/(name+'.lean')
        assert sha(candidate) == change['sha256'], f'wrong candidate: {name}'
        shutil.copyfile(candidate, out/info['file'])
        info.update(sha256=change['sha256'], owned=change['owned'])
    for name, count in release['affected_owned'].items():
        manifest['modules'][name]['owned'] = count
    (out/'manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(out)

if __name__ == '__main__':
    main()
