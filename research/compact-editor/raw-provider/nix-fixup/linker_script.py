"""Run the real hook over a GNU-linked package with a linker script ahead of an ELF library."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys

s = Path(sys.argv[1]).resolve()
d = s / 'script-cases'
d.mkdir()
winner = s / 'pack/winner'
script_dir = d / 'linker'
script_dir.mkdir()
candidate = script_dir / 'libfit.so'
shim = s / 'pack/RUNPATH-lean-tools'
tools = {
    'nixpkgs-0.15.2': Path((s / 'reference').read_text().strip()),
    'master': s / 'upstream/src/patchelf',
    'lean': s / 'editor/.lake/build/bin/patchelf',
}
env = os.environ.copy()
for key in ('LD_LIBRARY_PATH', 'dontPatchELF', 'PATCHELF_DEBUG'):
    env.pop(key, None)
for label, editor in tools.items():
    version = sp.check_output([editor, '--version'], text=True).strip()
    print(label, version, hashlib.sha256(editor.read_bytes()).hexdigest(), flush=True)

def load(file):
    proc = sp.run([sys.executable, '-c',
                   'import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).bound())', file],
                  env=env, capture_output=True, text=True)
    if not proc.returncode:
        return proc.stdout.strip()
    detail = proc.stderr.strip().splitlines()[-1]
    assert 'libfit.so' in detail
    return detail.replace(str(d), '<cases>')

script = f'/* GNU ld script: the real shared provider is below. */\nINPUT ( {winner}/libfit.so )\n'
candidate.write_text(script)
for after_miss in (False, True):
    dirs = ([d / 'absent'] if after_miss else []) + [script_dir, winner, s / 'pack/rival']
    spelling = ':'.join(map(str, dirs))
    base = d / ('miss-first.so' if after_miss else 'file-first.so')
    sp.run(['cc', '-shared', '-fPIC', '-nostdlib', '-Wl,--build-id=none,--enable-new-dtags,-rpath,' + spelling,
            '-x', 'c', '-', '-x', 'none', '-L' + str(script_dir), '-lfit', '-o', base],
           input=b'extern int answer(void);int bound(void){return answer();}', check=True)
    dynamic = sp.check_output(['readelf', '-d', base], text=True)
    assert '(NEEDED)' in dynamic and '[libfit.so]' in dynamic and '(RUNPATH)' in dynamic
    for kind, data in [('linker-script', script.encode()), ('short', b'other package data\n')]:
        candidate.write_bytes(data)
        before = load(base)
        assert before.startswith('OSError:')
        for label, editor in tools.items():
            tag = f'{kind}-{"after-enoent" if after_miss else "first"}-{label}'
            pkg = d / tag
            pkg.mkdir()
            out = pkg / 'engine.so'
            shutil.copy2(base, out)
            os.utime(out, (1000000000, 1000000000))
            trace = d / (tag + '.args')
            syscalls = d / (tag + '.calls')
            hook = sp.run(['strace', '-f', '-qq', '-s', '350', '-e', 'trace=%file', '-o', syscalls,
                           'bash', '-c', 'source "$1/predicate.sh"; source "$1/hook.sh"; prefix="$2"; eval "${fixupOutputHooks[0]}"',
                           'sh', s, pkg], env=dict(env, PATH=str(shim) + ':' + env['PATH'], TRACE=str(trace), PATCH=str(editor)),
                          capture_output=True, text=True)
            args = trace.read_text().splitlines()
            assert args[:2] == ['--shrink-rpath', str(out)] and len(args) == 3
            status = int(args[2].split()[1])
            path = sp.check_output([tools['nixpkgs-0.15.2'], '--print-rpath', out], text=True).strip()
            assert '(RUNPATH)' in sp.check_output(['readelf', '-d', out], text=True)
            after = load(out)
            candidate.unlink()
            assert load(base) == '31' and load(out) == '31'
            candidate.write_bytes(data)
            calls = syscalls.read_text().splitlines()
            assert any('"' + str(candidate) + '"' in call for call in calls)
            assert hook.returncode == 0
            changed = out.read_bytes() != base.read_bytes()
            assert (out.stat().st_mtime != 1000000000) == changed
            wins = label == 'nixpkgs-0.15.2' or (label == 'master' and after_miss)
            assert status == (0 if wins else 1) and changed == wins
            assert path == (str(winner) if wins else spelling) and after == ('31' if wins else before)
            print(tag, f'hook={hook.returncode} editor={status} changed={changed}',
                  'path=' + ('winner' if path == str(winner) else 'original' if path == spelling else path),
                  f'loader {before} -> {after}; without script 31',
                  hook.stderr.strip().replace(str(d), '<cases>'), flush=True)
        candidate.write_text(script)
