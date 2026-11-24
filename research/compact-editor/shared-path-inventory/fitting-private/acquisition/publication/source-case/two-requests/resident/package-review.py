"""Test one independently linked package against the computed in-place file theorem.
Call with the editor executable. LEAN_PATH must contain the joined SourceFile proof.
"""
from pathlib import Path
import os
import json
import runpy
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
kit = runpy.run_path(str(HERE / 'independent.py'))
old, new = 'liborchard-v1.so', 'libcider_v2.so'


def load(path, symbol):
    code = 'import ctypes as c,sys; h=c.CDLL(sys.argv[1]); print(h.client(),c.c_ubyte.in_dll(h,sys.argv[2]).value)'
    return sp.run([sys.executable, '-c', code, path, symbol], capture_output=True, text=True,
                  env={'LC_ALL': 'C', 'PATH': '/usr/bin:/bin', 'LD_BIND_NOW': '1'})


def publication(work, revision):
    # Compile only the released interpreter adapter for the existing unchanged POSIX primitive.
    for leaf in ['Output.lean', 'output.cpp']:
        (work / leaf).write_bytes(sp.check_output(
            ['git', '-C', HERE, 'show', revision + ':editor/Editor/' + leaf]))
    setup = {'plugins': [], 'package': 'elf_editor', 'options': {}, 'name': 'Editor.Output',
             'isModule': False, 'importArts': {}, 'dynlibs': []}
    (work / 'setup.json').write_text(json.dumps(setup))
    include = '-I' + str(Path(sp.check_output(['lean', '--print-prefix'], text=True).strip()) / 'include')
    sp.run(['lean', '--setup=setup.json', '-c', 'Output.c', 'Output.lean'], cwd=work, check=True)
    sp.run(['cc', include, '-fPIC', '-c', 'Output.c', '-o', 'Output.o'], cwd=work, check=True)
    sp.run(['c++', include, '-fPIC', '-shared', 'output.cpp', 'Output.o', '-o', 'ffi.so'], cwd=work, check=True)
    (work / 'Publish.lean').write_text("""import Main
#eval show IO Unit from do
  let name := (← IO.getEnv "ELF_REVIEW").get!
  IO.println (← mainBytes (["--replace-needed","liborchard-v1.so","libcider_v2.so",name].map String.toUTF8))
""")
    def execute(file):
        env = dict(os.environ, ELF_REVIEW=str(file))
        env.pop('PATCHELF_DEBUG', None)
        return sp.run(['lean', '--load-dynlib=' + str(work / 'ffi.so'), 'Publish.lean'],
                      cwd=work, env=env, capture_output=True, text=True, check=True)
    return execute


def check(work, tool, revision='7088f4f21'):
    vm = publication(work, revision)
    providers = work / 'providers'
    providers.mkdir()
    spec = work / 'api.ver'
    spec.write_text('PKG_1 { global: first; }; PKG_2 { global: second; local: *; } PKG_1;\n')
    for name, a, b in [(old, 23, 5), (new, 41, 7)]:
        kit['compile_c'](['-Wl,--version-script=' + str(spec), '-Wl,-soname,' + name,
                          '-x', 'c', '-', '-o', providers / name],
                         f'int first(void){{return {a};}} int second(void){{return {b};}}')
    read = work / 'Check.lean'
    read.write_text('''import SourceFile
#print axioms Resident.sourceFile
private def probe : IO Unit := do
  let src ← IO.FS.readBinFile (← IO.getEnv "ELF_REVIEW").get!
  let old := "liborchard-v1.so"; let new := "libcider_v2.so"
  let admitted := (Resident.sourceFile src old new).isSome
  IO.println admitted
  if admitted then
    match Resident.prediction src (Editor.Dynamic.replaceNeeded [(old.toUTF8,new.toUTF8)]) with
    | .ok ws => IO.FS.writeBinFile "predicted.so" (Editor.Header.emit src ws); IO.println ws.length
    | .error e => throw (IO.userError e)
#eval probe
''')
    for resident, symbol in [(True, new), (False, 'orchard_marker')]:
        file = work / ('resident.so' if resident else 'absent.so')
        kit['compile_c'](['-Wl,--build-id=none,--hash-style=both,-z,max-page-size=4096',
                          '-Wl,-rpath,$ORIGIN/providers', '-x', 'c', '-', '-x', 'none',
                          providers / old, '-o', file],
                         'extern int first(void), second(void); '
                         f'unsigned char observed __asm__("{symbol}")=107; '
                         'int client(void){return first()+second();}')
        sp.run(['strip', '--strip-unneeded', file], check=True)
        expected = work / 'predicted.so'
        expected.unlink(missing_ok=True)
        probe = sp.check_output(['lean', read], cwd=work, text=True, env=dict(os.environ, ELF_REVIEW=str(file)))
        assert '[propext, Classical.choice, Quot.sound]' in probe
        assert probe.splitlines()[1:] == (['true','2'] if resident else ['false'])
        prior, _, pool, off = kit['inspect'](file)
        assert load(file, symbol).stdout == '28 107\n'
        changed = work / 'changed.so'
        shutil.copyfile(file, changed)
        assert not sp.check_output([tool, '--replace-needed', old, new, changed])
        now, names, after, pos = kit['inspect'](changed)
        assert names == (b'$ORIGIN/providers', new.encode(), new.encode())
        assert load(changed, symbol).stdout == '48 107\n'
        vm_file = work / 'interpreted.so'
        shutil.copyfile(file, vm_file)
        assert vm(vm_file).stdout.strip() == '0' and vm_file.read_bytes() == changed.read_bytes()
        if resident:
            if os.geteuid() != 0:
                shutil.copyfile(file, vm_file)
                vm_file.chmod(0o444)
                failure = vm(vm_file)
                # Lean's #eval captures both handles. Check the native process streams separately.
                assert failure.stdout.splitlines()[-1] == '1' and 'permission denied' in failure.stdout.lower()
                shell = sp.run([tool, '--replace-needed', old, new, vm_file], capture_output=True)
                assert (shell.returncode, shell.stdout) == (1, b'') and b'permission denied' in shell.stderr.lower()
                assert vm_file.read_bytes() == file.read_bytes()
                vm_file.chmod(0o644)
            assert changed.read_bytes() == expected.read_bytes() and (off, pool) == (pos, after)
            assert now[1:] == (pool.index(new.encode()+b'\0'),)*2
            # A GNU section rename distinguishes run-time observations from the named public listing.
            renamed = work / 'named-away.so'
            sp.run(['objcopy', '--rename-section', '.dynamic=.xynamic', file, renamed], check=True)
            assert load(renamed,symbol).stdout == '28 107\n'
            reprobe = sp.check_output(['lean', read], cwd=work, text=True,
                                      env=dict(os.environ, ELF_REVIEW=str(renamed)))
            assert reprobe.splitlines()[1:] == ['true','2']
            for subject in [renamed, expected]:
                query = sp.run([tool, '--print-needed', subject], capture_output=True)
                assert query.returncode == 1 and not query.stdout and b"cannot find section '.dynamic'" in query.stderr
            keep = work / 'keep.so'
            keep.write_bytes(b'prior')
            combined = sp.run([tool, '--print-needed', '--replace-needed', old, new, '--output', keep, renamed], capture_output=True)
            assert combined.returncode == 1 and not combined.stdout and keep.read_bytes() == b'prior'
            assert vm(renamed).stdout.strip() == '0' and renamed.read_bytes() == expected.read_bytes()
            assert load(renamed,symbol).stdout == '48 107\n'

        else:
            assert not expected.exists() and new.encode()+b'\0' not in pool
        printed = work / 'printed.so'
        stdout = sp.check_output([tool, '--print-needed','--replace-needed',old,new,'--output',printed,file])
        assert stdout == (old+'\n').encode() and printed.read_bytes() == changed.read_bytes()
        dep = providers / new
        spare = providers / 'withdrawn'
        dep.rename(spare)
        try:
            assert load(file,symbol).stdout == '28 107\n' and new in load(changed,symbol).stderr
        finally:
            spare.rename(dep)
        print(file.name, 'source certificate', resident, 'offsets', prior, now, 'pool', off, pos, 'client 28 -> 48, object 107')


if __name__ == '__main__':
    with TemporaryDirectory(prefix='patchelf-versioned-package-review-') as tmp:
        check(Path(tmp), Path(sys.argv[1]).resolve(), sys.argv[2] if len(sys.argv) > 2 else '7088f4f21')
