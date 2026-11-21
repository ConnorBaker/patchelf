"""Reopen both actual ELF32 dependency enumerators after pinned upstream ADD."""
from pathlib import Path
import gzip, hashlib, importlib.util, json, subprocess, sys, tempfile
repo, tool = map(lambda p: Path(p).resolve(), sys.argv[1:])
pin = '912e9c71f720acba80fd6ded84fa51b76ca7d18b'
sha = lambda b: hashlib.sha256(b).hexdigest()
expected = '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
assert sha(tool.read_bytes()) == expected
fetch = lambda p: subprocess.check_output(['git', '-C', repo, 'show', pin+':lean/tests/fixtures/'+p])
rows = []
with tempfile.TemporaryDirectory(prefix='add-upstream-readings-') as td:
    d = Path(td)
    for n in ['add-needed-anchor.py', 'elf32_roles.py']:
        (d/n).write_bytes(fetch(n))
    sys.path.insert(0, td)
    spec = importlib.util.spec_from_file_location('anchor', d/'add-needed-anchor.py')
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    for filename, digest in m.SOURCES:
        original = gzip.decompress(fetch(filename))
        assert sha(original) == digest
        src = d/filename
        src.write_bytes(original)
        anchor = m.compiled_address(original)
        for label, names in [('one', ['libfoo.so']), ('pair', ['libfoo.so', 'libbar.so'])]:
            out = d/(filename+'.'+label)
            argv = sum([['--add-needed', n] for n in names], [])
            result = subprocess.run([tool, *argv, '--output', out, src], capture_output=True)
            assert src.read_bytes() == original
            observed = {}
            if result.returncode == 0:
                image = m.Image(out.read_bytes())
                header = m.only([p for p in image.programs if p[0] == 2])[2]
                for role, va in [('header', header), ('compiled', anchor)]:
                    try:
                        observed[role] = [n.decode() for n in image.names(va)]
                    except (IndexError, AssertionError) as error:
                        observed[role] = {'error': type(error).__name__}
            rows.append({'source': digest, 'names': names, 'returncode': result.returncode,
                         'observed': observed, 'sha256': sha(out.read_bytes()) if out.exists() else None})
print(json.dumps({'reference_sha256': expected, 'rows': rows}, indent=2))
