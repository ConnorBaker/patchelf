"""Compare the same original slots in the derived, released Lean and upstream files."""
import contextlib
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import compare
import native
from metadata import client

UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
LLD = '/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin'
VERSIONED = HERE.parent / 'versioned-call.py'


def upstream(work):
    for file in ['patchelf.cc', 'patchelf.h', 'elf.h']:
        data = sp.check_output(['git', '-C', native.REPO, 'show', UPSTREAM + ':src/' + file])
        (work / file).write_bytes(data)
    sp.run(['c++', '-std=c++17', '-DPAGESIZE=4096', '-DPACKAGE_STRING="upstream"',
            'patchelf.cc', '-o', 'upstream'], check=True, cwd=work)
    return work / 'upstream'


def inspect(file, provider, slots):
    binary = file.read_bytes()
    strings = ['libversions.so', 'librevision.so', '$ORIGIN/old', '$ORIGIN/new']
    offsets = {text: [i for i in range(len(binary)) if binary.startswith(text.encode()+b'\0', i)]
               for text in strings}
    effects = sp.check_output([sys.executable, '-B', VERSIONED, '--inspect', file, provider, *slots],
                              text=True, env={'PATH': os.defpath}).split()
    return dict(bytes=len(binary), sha256=native.sha(file), spellings=offsets, process=list(map(int, effects)))


def replay(work):
    regular = work / 'lld'
    regular.mkdir()
    with contextlib.redirect_stdout(sys.stderr):
        runpy.run_path(str(VERSIONED))['check'](regular)
    env = {'PATH': str(compare.SDK) + ':' + os.defpath, 'LEAN_PATH': str(regular)}
    sp.run(['lean', '-DwarningAsError=true', '-o', regular / 'FixedSpelling.olean', 'FixedSpelling.lean'],
           env=env, cwd=HERE, check=True)
    shutil.copyfile(HERE / 'FixedSpelling.lean', regular / 'FixedSpelling.lean')
    sp.run(['leanchecker', '--fresh', 'FixedSpelling'], cwd=regular, env=env, check=True, stdout=sys.stderr)
    official = upstream(work)
    selected = regular / 'moved' / 'prefix'
    for root in ['upstream-prefix', 'direct-prefix']:
        shutil.copytree(selected / 'new', work / root / 'new')
    lean = ['lean', '-DwarningAsError=true', '--run', HERE / 'Readback.lean']
    report = {}
    for version, expected in [('V1', 35), ('V2', 88)]:
        filename = version + '.so'
        original = regular / 'source' / filename
        direct, upstream_file = (work / root / filename for root in ['direct-prefix', 'upstream-prefix'])
        slots = [str(client(original, watched=symbol)['slot']) for symbol in ['api', 'left', 'right']]
        old, new, path = 'libversions.so', 'librevision.so', '$ORIGIN/new'
        sp.run([*lean, original, direct, old, new, path, *slots], env=env, check=True, stdout=sys.stderr)
        sp.run([official, '--replace-needed', old, new, '--set-rpath', path, '--output', upstream_file, original], check=True)
        outputs = [('source', original, 'old/' + old), ('direct', direct, 'new/' + new),
                   ('selected', selected / filename, 'new/' + new), ('upstream', upstream_file, 'new/' + new)]
        observed = {kind: inspect(file, file.parent / lib, slots) for kind, file, lib in outputs}
        assert all(v['process'] == observed['source']['process'] and v['process'][-2:] == [expected,3]
                   for v in observed.values())
        a, b = original.read_bytes(), direct.read_bytes()
        assert len(a) == len(b) and observed['direct']['spellings'][old] == []
        report[version] = dict(slots=slots, changed=[i for i in range(len(a)) if a[i] != b[i]], files=observed)
    gnu = native.GEN['build'](work, 'version')
    denied = sp.run([*lean, gnu, work / 'refused', 'libold.so', 'libanswer.so',
                     '$ORIGIN:long-original-directory', '131072'], env=env, capture_output=True, text=True)
    assert denied.returncode and 'equal-width' in denied.stderr and not (work / 'refused').exists()
    return dict(upstream=UPSTREAM, selected=compare.RELEASE, native_sha256=native.sha(native.EDITOR),
                source_sha256=native.sha(HERE / 'FixedSpelling.lean'), gnu_refusal=denied.stderr.strip(), lld=report)


if __name__ == '__main__':
    os.environ['PATH'] = LLD + ':' + os.environ['PATH']
    with tempfile.TemporaryDirectory(prefix='patchelf-fixed-package-') as scratch:
        print(json.dumps(replay(Path(scratch)), indent=2))
