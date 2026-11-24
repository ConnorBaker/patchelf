"""Retest installed Nix/Conda interpreter and DEBUG cases on a supplied ordinary editor."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

repo = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(repo/'editor/tests'))
from program_headers import headers

sources = json.loads((repo/'editor/tests/upstream-suite.json').read_text())
editor, scanner = [Path(a).resolve() for a in sys.argv[1:]]
env = {'LC_ALL': 'C', 'PATH': os.defpath}


def run(*args):
    p = subprocess.run(args, env=env, capture_output=True, check=True)
    assert not p.stderr, p.stderr
    return p.stdout


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


records = []
with tempfile.TemporaryDirectory(prefix='p', dir='/tmp') as tmp:
    top = Path(tmp)
    for spec in sources['installed_interpreter']['cases']:
        src = Path(spec['original'])
        assert sha(src) == spec['original_sha256']
        original = run(src, *spec['argv'])
        assert original.decode() == spec['expected_stdout'] and sha(Path(spec['interpreter'])) == spec['loader_sha256']
        folder = top/spec['package']
        (folder/'bin').mkdir(parents=True)
        (folder/'lib').symlink_to(src.parent.parent/'lib')
        refs = run(scanner, src, *spec['eligible_store_names']).decode().splitlines()
        assert refs == spec['original_nar_hash_parts']
        for label, suffix in [('short',''),('long','x'*100)]:
            alias = top/(spec['package'][0]+suffix)
            alias.symlink_to(spec['interpreter'])
            out = folder/'bin'/label
            path = os.fsencode(alias)
            assert (len(path) < len(spec['interpreter'])) == (label == 'short')
            run(editor, '--set-interpreter', alias, '--output', out, src)
            raw = out.read_bytes()
            pt, = [p for p in headers(out)[1] if p[0] == 3]
            assert raw[pt[2]:pt[2]+pt[5]] == path+b'\0'
            section = folder/'interp'
            run('objcopy','--dump-section',f'.interp={section}',out,folder/'objcopy-output')
            assert section.read_bytes() == path+b'\0' and run(editor,'--print-interpreter',out) == path+b'\n'
            assert run(out, *spec['argv']) == original
            assert run(scanner,out,*spec['eligible_store_names']).decode().splitlines() == refs
            records.append(dict(package=spec['package'],source=sha(src),request=os.fsdecode(path),
                                output=sha(out),text=original.decode(),mode=label,nar=refs))
    debug = sources['installed_debug']
    src, out = Path(debug['source']), top/'libzstd.so'
    assert sha(src) == debug['original']['sha256']
    run(editor, '--add-debug-tag', '--output', out, src)
    reader, = repo.glob('research/production-cli-parity/**/after-clean/native-load.py')
    baseline = run(sys.executable,'-IS',reader,'load',src,'None')
    assert run(sys.executable,'-IS',reader,'load',out,'None') == baseline
    assert sha(out) == debug['edited']['sha256']
    records.append(dict(package='Conda zstd DSO',source=sha(src),output=sha(out),loader=baseline.decode()))
print(json.dumps(records, indent=2))
