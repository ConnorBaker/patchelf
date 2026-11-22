"""Re-elaborate the three changed product imports with Lake's package settings."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ORDER = ('Patchelf.Elf.PrivateNeededSpelling', 'Patchelf.CLI.Flags', 'Patchelf.Main')
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ir')


def compare(sdk, product, delta):
    lib = product / '.lake/build/lib/lean'
    ir = product / '.lake/build/ir'
    receipts = {}
    for package in (True, False):
        with TemporaryDirectory(prefix='patchelf-package-facets-') as tmp:
            out = Path(tmp)
            for name in ORDER:
                stem = Path(*name.split('.'))
                setup = json.loads((ir / stem.with_suffix('.setup.json')).read_bytes())
                assert setup['package'] == 'patchelf' and setup['name'] == name
                if not package:
                    del setup['package']
                for dep, paths in setup['importArts'].items():
                    if dep in ORDER:
                        paths[:] = [str(out / Path(*dep.split('.')).with_suffix(''.join(Path(p).suffixes)))
                                    for p in paths]
                        assert all(Path(p).is_file() for p in paths)
                cfg = out / 'setup.json'
                cfg.write_text(json.dumps(setup))
                target = out / stem.with_suffix('.olean')
                target.parent.mkdir(parents=True,exist_ok=True)
                env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in
                           (lib, product / '.lake/packages/Cli/.lake/build/lib/lean')))
                subprocess.run([sdk / 'lean', str(stem.with_suffix('.lean')), '-o', target, '--setup', cfg],
                               cwd=product, env=env, check=True)
                facets = {s: hashlib.sha256((out / stem.with_suffix(s)).read_bytes()).hexdigest() for s in SUFFIXES}
                if package:
                    assert all(h == hashlib.sha256((lib / stem.with_suffix(s)).read_bytes()).hexdigest()
                               for s,h in facets.items())
                    receipts[name] = facets
                else:
                    assert facets == delta[name]['facets'], name
    return receipts


if __name__ == '__main__':
    d = json.load(gzip.open(HERE / 'bindings-delta.json.gz'))['changed']
    print(json.dumps(compare(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), d),
                     sort_keys=True, indent=2))
