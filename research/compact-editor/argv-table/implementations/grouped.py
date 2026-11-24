"""Exercise the two grouped switches absent from the 68-row argv comparison."""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

fixtures = Path(__file__).resolve().parents[2] / 'plain-output/gnu-packages/fixtures.sh'
soname = 'liboutput-example.so.1'
flags = [['--print-soname'], ['--add-debug-tag'], ['--print-soname', '--add-debug-tag'],
         ['--add-debug-tag', '--print-soname', '--add-debug-tag', '--print-soname']]

def run(argv):
    return subprocess.run(argv, capture_output=True, text=True)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def measure(tools):
    rows = {}
    with tempfile.TemporaryDirectory(prefix='patchelf-grouped-words.') as name:
        root = Path(name)
        subprocess.run(['sh', fixtures], cwd=root, check=True)
        source = root / 'dso.full'
        assert '(DEBUG)' not in run(['readelf', '-d', source]).stdout
        for exe in tools:
            observations = []
            for args in flags:
                dest = root / 'moved/lib' / soname
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(root/'app.full', root/'moved/app')
                cmd = run([exe, *args, '--output', dest, source])
                assert cmd.returncode == 0 and cmd.stdout == (soname+'\n' if '--print-soname' in args else '')
                debug = run(['readelf', '-d', dest]).stdout.count('(DEBUG)')
                assert debug == int('--add-debug-tag' in args)
                digest = sha(dest)
                ok = run([root/'moved/app'])
                dest.unlink()
                missing = run([root/'moved/app'])
                assert (ok.returncode,ok.stdout,missing.returncode) == (0,'provider 73\n',127)
                observations.append(dict(args=args, stdout=cmd.stdout, stderr=cmd.stderr, file=digest,
                                         debug=debug, guest=ok.stdout, withdrawn=missing.returncode))
            rows[sha(exe)] = observations
        return dict(source=sha(source), caller=sha(root/'app.full'), products=rows)

if __name__ == '__main__':
    destination, *tools = map(Path, sys.argv[1:])
    destination.write_text(json.dumps(measure([t.resolve() for t in tools]), indent=2)+'\n')
