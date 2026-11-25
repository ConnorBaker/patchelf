"""Observe the version owner and the resolved relocation on the same moved ELF."""
import ctypes as C
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

REPO = Path(__file__).resolve().parents[3]
GENERATOR = REPO / 'research/compact-editor/shared-path-inventory/ordered-resident/packages.py'
EDITOR = REPO / 'editor/.lake/build/bin/patchelf'
GEN = runpy.run_path(str(GENERATOR))


def alternate(root, soname, version_script):
    root.mkdir()
    (root / 'provider.c').write_text(
        'int answer(void) { return 79; }\nint marker(void) { return 0; }\n')
    (root / 'version.map').write_text(version_script)
    sp.run(['cc', '-shared', '-nostdlib', '-fPIC', 'provider.c',
            '-Wl,--version-script=version.map,-soname,' + soname,
            '-o', 'prior.so'], cwd=root, check=True)
    return root / 'prior.so'


def prepare(work: Path, editor: Path):
    original = GEN['build'](work, 'version')
    moved = work / 'moved'
    moved.mkdir()
    edited = moved / 'client.so'
    origin = moved / 'libanswer.so'
    shutil.copyfile(original.parent / 'libanswer.so', origin)
    sp.run([editor, '--replace-needed', 'libold.so', 'libanswer.so',
            '--output', edited, original], check=True)
    missing = work / 'missing' / 'client.so'
    missing.parent.mkdir()
    shutil.copyfile(edited, missing)
    composed = work / 'composed' / 'client.so'
    composed_origin = composed.parent / 'lib' / 'libanswer.so'
    composed_origin.parent.mkdir(parents=True)
    shutil.copyfile(origin, composed_origin)
    sp.run([editor, '--replace-needed', 'libold.so', 'libanswer.so', '--set-rpath',
            '$ORIGIN/lib', '--output', composed, original], check=True)
    api1 = 'API_1 { global: answer; local: *; };\n'
    api2 = api1.replace('API_1', 'API_2')
    two_versions = 'API_1 { global: marker; }; API_2 { global: answer; local: *; } API_1;\n'
    return dict(original=original, edited=edited, old=original.parent / 'libold.so',
                origin=origin, missing=missing, composed=composed, composed_origin=composed_origin,
                same=alternate(work / 'matching', 'libanswer.so', api1),
                bad=alternate(work / 'wrong-version', 'libanswer.so', api2),
                other=alternate(work / 'different', 'libanother.so', api1),
                wrong_symbol=alternate(work / 'wrong-symbol', 'libanswer.so', two_versions))


# Label, client, resident and scope, version-check owner, relocation supplier, call or failure phase.
CASES = [
    ('original', 'original', None, None, 'old', 'old', 17),
    ('original other SONAME global', 'original', 'other', 'GLOBAL', 'old', 'other', 79),
    ('moved', 'edited', None, None, 'origin', 'origin', 53),
    ('renamed and repathed', 'composed', None, None, 'composed_origin', 'composed_origin', 53),
    ('provider absent', 'missing', None, None, None, None, 'object'),
    ('matching SONAME local', 'edited', 'same', 'LOCAL', 'same', 'same', 79),
    ('wrong version local', 'edited', 'bad', 'LOCAL', 'bad', None, 'version'),
    ('version exists on different symbol', 'edited', 'wrong_symbol', 'LOCAL',
     'wrong_symbol', None, 'symbol'),
    ('other SONAME local', 'edited', 'other', 'LOCAL', 'origin', 'origin', 53),
    ('other SONAME global', 'edited', 'other', 'GLOBAL', 'origin', 'other', 79),
    ('other SONAME LD_PRELOAD', 'edited', 'other', 'PRELOAD', 'origin', 'other', 79),
]


class DlInfo(C.Structure):
    _fields_ = [('fname', C.c_char_p), ('base', C.c_void_p),
                ('sname', C.c_char_p), ('saddr', C.c_void_p)]


def locate(address):
    info = DlInfo()
    dladdr = C.CDLL(None).dladdr
    dladdr.argtypes, dladdr.restype = [C.c_void_p, C.POINTER(DlInfo)], C.c_int
    assert dladdr(address, C.byref(info)) == 1
    return info


def child(client, prior, mode, slot):
    if mode in ('LOCAL', 'GLOBAL'):
        earlier = C.CDLL(prior, mode=os.RTLD_NOW | getattr(os, 'RTLD_' + mode))
    try:
        package = C.CDLL(client, mode=os.RTLD_NOW | os.RTLD_LOCAL)
    except OSError as error:
        print(error)
        return 23
    base = locate(C.cast(package.call, C.c_void_p)).base
    target = C.c_void_p.from_address(base + int(slot)).value
    bound = locate(target)
    assert bound.sname == b'answer' and bound.saddr == target
    print(json.dumps(dict(call=package.call(), provider=os.fsdecode(bound.fname),
                          offset=target-bound.base,
                          retained=[C.c_ubyte.in_dll(package, n).value for n in GEN['labels'].values()])))
    return 0


def reloc_offset(client):
    listing = sp.check_output(['readelf', '-rW', client], text=True)
    [row] = [line for line in listing.splitlines()
             if 'JUMP_SLOT' in line and 'answer@API_1' in line]
    return str(int(row.split()[0], 16))


def run_cases(work, files):
    cases = {}
    for label, subject, prior, mode, owner, supplier, expected in CASES:
        env = {'PATH': os.defpath, 'LC_ALL': 'C', 'LD_DEBUG': 'versions,bindings'}
        if mode == 'PRELOAD':
            env['LD_PRELOAD'] = str(files[prior])
        client = files[subject]
        args = [sys.executable, '-B', __file__, '--child', str(client),
                str(files[prior]) if prior else '', mode or '', reloc_offset(client)]
        result = sp.run(args, text=True, capture_output=True, env=env, cwd=work)

        def stable(line):
            return re.sub(r'^\s*\d+:\s*', '', line).replace(str(work), '$WORK')

        trace = [stable(line) for line in result.stderr.splitlines()
                 if str(client) in line and 'API_1' in line and
                 ('checking for version' in line or
                  ('binding file' in line and "`answer'" in line) or
                  'version lookup error' in line or 'symbol lookup error' in line)]

        def trace_owner(prefix, pattern):
            lines = [line for line in trace if line.startswith(prefix)]
            if not lines:
                return None
            [line] = lines
            name = re.search(pattern, line).group(1)
            return next(key for key, path in files.items() if name == stable(str(path)))

        observed_owner = trace_owner('checking for version', r"' in file (.*?) \[0\]")
        observed_supplier = trace_owner('binding file', r" to (.*?) \[0\]")
        assert (owner, supplier) == (observed_owner, observed_supplier), (label, trace)
        obs = dict(status=result.returncode, obligation=observed_owner, binding=observed_supplier,
                   trace=trace, call=None, offset=None)
        if isinstance(expected, int):
            assert result.returncode == 0, (label, result.stdout, result.stderr[-2000:])
            effect = json.loads(result.stdout)
            assert effect['call'] == expected and effect['retained'] == [1, 1, 1, 1], (label, effect)
            assert os.path.samefile(effect['provider'], files[supplier])
            obs.update(phase='success', call=effect['call'], offset=effect['offset'], retained=effect['retained'])
        else:
            output = stable(result.stdout.strip())
            assert result.returncode == 23, (label, result.returncode, output)
            if 'libanswer.so' in output and 'No such file' in output:
                phase = 'object'
            elif "version `API_1' not found" in output and stable(str(files[owner])) in output:
                phase = 'version'
            elif 'undefined symbol: answer, version API_1' in output and stable(str(client)) in output:
                phase = 'symbol'
            else:
                raise AssertionError((label, output))
            assert phase == expected, (label, phase)
            obs.update(phase=phase, error=output)
        cases[label] = obs
    return cases


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(editor):
    readelf = sp.check_output(['readelf', '--version'], text=True).splitlines()[0]
    compiler = sp.check_output(['cc', '-dumpfullversion'], text=True).strip()
    with tempfile.TemporaryDirectory(prefix='patchelf-moved-provider-') as scratch:
        work = Path(scratch)
        files = prepare(work, editor)
        return dict(machine=os.uname().machine, libc=os.confstr('CS_GNU_LIBC_VERSION'),
                    cc=compiler, readelf=readelf, editor_sha256=sha(editor),
                    generator_sha256=sha(GENERATOR),
                    sha256={role: sha(obj) for role, obj in files.items()},
                    cases=run_cases(work, files))


if __name__ == '__main__':
    if sys.argv[1:2] == ['--child']:
        sys.exit(child(*sys.argv[2:]))
    print(json.dumps(run(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else EDITOR), indent=2))
