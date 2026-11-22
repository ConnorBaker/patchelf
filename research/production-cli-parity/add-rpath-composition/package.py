"""Test separate ADD invocations and repeated options with a cwd-only ELF provider."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

PINNED = {
    'upstream': '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261',
    'lean': '9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981',
}
PROVIDER = 'libpatchelf_component_probe.so'
OLD = '$ORIGIN/absent'
TAIL = '$ORIGIN/tail'


def digest(path):
    with path.open('rb') as data:
        return hashlib.file_digest(data, 'sha256').hexdigest()


def run(editor_paths):
    env = {k: v for k, v in os.environ.items() if not k.startswith('LD_') and k != 'PATCHELF_DEBUG'}
    def command(argv, cwd, **kwargs):
        return subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True, **kwargs)
    with TemporaryDirectory(prefix='patchelf-add-components-') as d:
        work = Path(d)
        present, empty, pkg = (work / x for x in ('provider', 'empty', 'package'))
        for directory in (present, empty, pkg):
            directory.mkdir()
        (work / 'provider.c').write_text('int component_probe(void) { return 917; }\n')
        (work / 'caller.c').write_text('extern int component_probe(void); int value(void) { return component_probe(); }\n')
        compile_args = ['cc', '-shared', '-fPIC', '-nostdlib', '-Wl,--build-id=none']
        command([*compile_args, 'provider.c', '-Wl,-soname,' + PROVIDER, '-o', present / PROVIDER], work, check=True)
        source = pkg / 'source.so'
        command([*compile_args, 'caller.c', '-L' + str(present), '-Wl,--no-as-needed', '-l:' + PROVIDER,
                 '-Wl,--enable-new-dtags,-rpath,' + OLD, '-o', source], work, check=True)
        def observe(path):
            dynamic = command(['readelf', '-Wd', path], work, check=True).stdout
            names = re.findall(r'\(NEEDED\).*?\[(.*?)\]', dynamic)
            searches = re.findall(r'\((RUNPATH|RPATH)\).*?\[(.*?)\]', dynamic)
            assert names == [PROVIDER] and len(searches) == 1
            def read(cwd):
                code = 'import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())'
                q = command([sys.executable, '-I', '-c', code, path], cwd)
                if q.returncode:
                    assert PROVIDER in q.stderr and 'No such file or directory' in q.stderr, q.stderr
                    return 'provider missing'
                return int(q.stdout)
            return dict(sha256=digest(path), needed=names, search=list(searches[0]),
                        with_provider_in_cwd=read(present), empty_cwd=read(empty))
        original = observe(source)
        assert original['search'] == ['RUNPATH', OLD] and original['with_provider_in_cwd'] == 'provider missing'
        result = {'source': original, 'provider': digest(present / PROVIDER), 'editors': {}}
        for name, exe in editor_paths.items():
            assert digest(exe) == PINNED[name]
            rows = {}
            for label, prior, args in [
                ('empty', 'source', ['--add-rpath', '']),
                ('then_tail', 'empty', ['--add-rpath', TAIL]),
                ('repeated_flag', 'source', ['--add-rpath', '', '--add-rpath', TAIL]),
                ('one_tail', 'source', ['--add-rpath', TAIL]),
                ('colon_tail', 'source', ['--add-rpath', ':' + TAIL]),
            ]:
                src = source if prior == 'source' else pkg / (name + '-' + prior)
                dest = pkg / (name + '-' + label)
                before = digest(src)
                q = command([exe, *args, '--output', dest, src], work)
                assert q.returncode == 0 and digest(src) == before, (name,label,q.returncode,q.stderr)
                rows[label] = observe(dest)
            for label, text, loaded in [('empty', OLD + ':', 917), ('then_tail', OLD + '::' + TAIL, 917),
                                        ('repeated_flag', OLD + ':' + TAIL, 'provider missing'),
                                        ('one_tail', OLD + ':' + TAIL, 'provider missing'),
                                        ('colon_tail', OLD + '::' + TAIL, 917)]:
                row = rows[label]
                assert (row['search'], row['with_provider_in_cwd'], row['empty_cwd']) == (
                    ['RUNPATH', text], loaded, 'provider missing'), (name, label, row)
            result['editors'][name] = rows
        assert digest(source) == original['sha256']
        return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('upstream', type=Path)
    parser.add_argument('lean', type=Path)
    args = parser.parse_args()
    print(json.dumps(run({name: getattr(args, name).resolve() for name in PINNED}), indent=2, sort_keys=True))
