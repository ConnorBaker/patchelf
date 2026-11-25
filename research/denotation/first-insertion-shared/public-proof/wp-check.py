"""Replay the same public theorem and GNU sources using the WP named-section proof."""
import hashlib
from pathlib import Path
import subprocess
import tempfile

import check

ORIGINAL = '0df82f6eba1aa369441f8609286c6ae76191378b'


def main():
    here = check.HERE
    relative = here.relative_to(check.ROOT)
    with tempfile.TemporaryDirectory(prefix='patchelf-named-wp-') as directory:
        work = Path(directory)
        (work / 'source').symlink_to(here.parent / 'source', target_is_directory=True)
        proofs = work / 'public-proof'
        proofs.mkdir()
        paths = check.git('ls-tree', '-r', '--name-only', ORIGINAL, '--', str(relative)).decode().splitlines()
        for path in paths:
            if path.endswith('.lean'):
                (proofs / Path(path).name).write_bytes(check.git('show', f'{ORIGINAL}:{path}'))
        source = proofs / 'NamedFile.lean'
        old = source.read_bytes()
        subprocess.run(['patch', '-s', '-p1', '-i', here / 'site-scope-wp.patch'], cwd=proofs, check=True)
        new = source.read_bytes()
        assert (len(old.splitlines()), len(old), len(new.splitlines()), len(new)) == (165, 9437, 167, 9586)
        check.HERE = proofs
        selected = check.ROOT / 'editor/.lake/build/bin/patchelf'
        assert hashlib.sha256(selected.read_bytes()).hexdigest() == 'd160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff'
        check.check(None, selected)


if __name__ == '__main__':
    main()
