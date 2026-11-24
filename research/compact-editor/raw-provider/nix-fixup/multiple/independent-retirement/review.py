"""Run with the selected and replacement editor package roots, both already built."""
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

old, new = (Path(p).resolve() for p in sys.argv[1:])
here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / 'editor/lean-toolchain').is_file())
fixtures = repo / 'research/compact-editor/shared-path-inventory/fitting-private'
source_case = fixtures / 'acquisition/publication/source-case'


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def lean(editor, file, **variables):
    libs = [editor / 'proofs/.lake/build/lib/lean', editor / '.lake/build/lib/lean',
            editor / 'proofs/.lake/packages/batteries/.lake/build/lib/lean']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), **variables)
    return subprocess.check_output(['lean', '-DwarningAsError=true', file], env=env, text=True)


def types(work, editor):
    audit = (editor / 'proofs/Audit.lean').read_text().split('let roots :=', 1)[1].split('unless (← collectAxioms', 1)[0]
    names = re.findall(r'``([\w.]+)', audit)
    assert len(names) == len(set(names))
    file = work / 'Exprs.lean'
    file.write_text('import Audit\nopen Lean in\nrun_meta do\n  let roots := [' +
                    ', '.join(chr(96) * 2 + n for n in names) + ']\n' +
                    '  for name in roots do\n    let i ← getConstInfo name\n' +
                    '    let digest ← IO.Process.run {cmd := "sha256sum"} (some (toString (repr i.type)))\n' +
                    '    IO.println s!"{name} {digest.trimAscii.toString.take 64}"\n')
    data = lean(editor, file)
    print(editor, len(names), 'public types', hashlib.sha256(data.encode()).hexdigest())
    return dict(line.split() for line in data.splitlines())


def probe(editor, src, target):
    predicted = src.parent / 'predicted.so'
    predicted.write_bytes(b'sentinel')
    output = src.parent / 'ordinary.so'
    output.write_bytes(b'sentinel')
    message = lean(editor, source_case / 'Probe.lean', FIT_ELF=str(src), FIT_PATH=target,
                   FIT_RESULT=str(predicted)).strip()
    proc = subprocess.run([editor / '.lake/build/bin/patchelf', '--set-rpath', target, '--output', output, src],
                          capture_output=True)
    assert proc.stdout == b''
    if message == 'qualified':
        assert proc.returncode == 0 and predicted.read_bytes() == output.read_bytes()
    else:
        assert predicted.read_bytes() == b'sentinel'
    return message, proc.returncode, proc.stderr, output.read_bytes()


with tempfile.TemporaryDirectory(prefix='patchelf-source-review-') as temp:
    w = Path(temp)
    a, b = types(w, old), types(w, new)
    assert len(a) == 32 and len(b) == 33 and b.keys() - a.keys() == {'NixFixup.construct'}
    assert all(b[name] == value for name, value in a.items())
    assert lean(old, here / 'Claims.lean') == lean(new, here / 'Claims.lean')

    fit = module('fitting', fixtures / 'check.py')
    package = module('versioned', source_case / 'two-requests/compare.py')
    versions = module('records', source_case / 'two-requests/resident/version-sites/observations.py')
    fit.providers(w)
    shutil.copytree(w / 'new', w / 'other')
    for name, delta in [('leading', 0), ('directory', 8)]:
        file = w / (name + '.so')
        fit.build(w, file, 0, False, True)
        _, va, _, _ = fit.facts(file.read_bytes())
        fit.build(w, file, va + delta, False, True)
    private, shared = w / 'private', w / 'shared'
    for directory in (private, shared):
        directory.mkdir()
        package.package(directory, directory == shared)
    malformed, _ = versions.two_records(w / 'pair')
    cases = [(w/'leading.so', 'new'), (w/'directory.so','new'), (w/'directory.so','other'),
             (private/'source.so','new'), (shared/'source.so','new'), (malformed,'new')]
    expected_old = ['qualified', 'refused original mapped reader observes a changed byte', 'qualified',
                    'qualified', 'refused different named dependency/path roster',
                    'refused unsupported version record revision']
    generic = 'refused requires a fitting private RUNPATH'
    expected_new = ['qualified', generic, 'qualified', 'qualified', 'qualified', generic]
    for (src,name), om,nm in zip(cases,expected_old,expected_new,strict=True):
        left, right = (probe(editor,src,'$ORIGIN/'+name) for editor in (old,new))
        assert (left[0],right[0]) == (om,nm) and left[1:] == right[1:]
        if src == malformed:
            assert (right[1],right[2],right[3]) == (1,b'patchelf: unsupported version record revision\n',b'sentinel')
        if src.parent == shared:
            predicted = shared/'predicted.so'
            i, names, *_ = package.inspect(src)
            j, fresh, *_ = package.inspect(predicted)
            assert i == j and names[1:] == fresh[1:] and fresh[0] == b'$ORIGIN/new'
            assert i[0] + len(names[0]) == i[1] + len(names[1]) and i[1] == i[2]
            assert (package.load(src),package.load(predicted)) == (17,29)
            print('shared NEEDED and version-file suffix:', i, 'provider 17 -> 29')
        print(src.relative_to(w),name,om,'->',nm,'ordinary rc',right[1])
