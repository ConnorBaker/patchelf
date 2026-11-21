#!/usr/bin/env python3
"""Fresh, auto-cleaned 53-module old/new compatibility replay; no native build."""
import argparse, gzip, hashlib, json, os, pathlib, shutil, subprocess, tempfile
p = argparse.ArgumentParser()
p.add_argument('--repository', required=True, type=pathlib.Path)
p.add_argument('--sdk-bin', required=True, type=pathlib.Path)
a = p.parse_args()
here = pathlib.Path(__file__).resolve().parent
record = json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
sha = lambda b: hashlib.sha256(b).hexdigest()
for name, digest in record['compiler'].items():
    assert sha((a.sdk_bin/name).read_bytes()) == digest, name
for names in record['proof'].values():
    for name, item in names.items():
        assert sha((here/(name+'.lean')).read_bytes()) == item['source'], name
with tempfile.TemporaryDirectory(prefix='mips-success-compat-') as temporary:
    root = pathlib.Path(temporary)
    def run(command, lib):
        env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(a.sdk_bin)+os.pathsep+os.environ['PATH'])
        subprocess.run(command, env=env, check=True)
    def compile_module(name, src, lib):
        target = lib/pathlib.Path(name.replace('.', '/'))
        target.parent.mkdir(parents=True, exist_ok=True)
        run([str(a.sdk_bin/'lean'), '--root', str(src), '-o', str(target)+'.olean',
             str(src/pathlib.Path(name.replace('.', '/')+'.lean'))], lib)
    for label in ['old', 'new']:
        commit = record[label]
        modules = record['production'][commit]
        src, lib = root/label/'src', root/label/'lib'
        src.mkdir(parents=True); lib.mkdir()
        done = set()
        def visit(name):
            if name in done: return
            for dep in modules[name]['deps']: visit(dep)
            item = modules[name]
            relative = pathlib.Path(name.replace('.', '/')+'.lean')
            data = subprocess.check_output(['git', '-C', str(a.repository), 'show',
                                            commit+':lean/'+str(relative)])
            assert sha(data) == item['source'], (label, name)
            target = src/relative
            target.parent.mkdir(parents=True, exist_ok=True); target.write_bytes(data)
            if label == 'new' and name != 'Patchelf.Elf.ClassPathSlot':
                assert item['source'] == record['production'][record['old']][name]['source']
                stem = pathlib.Path(name.replace('.', '/'))
                (lib/stem).parent.mkdir(parents=True, exist_ok=True)
                for suffix in ['.olean', '.olean.private', '.olean.server', '.ir']:
                    original = pathlib.Path(str(root/'old'/'lib'/stem)+suffix)
                    if original.exists(): shutil.copyfile(original, pathlib.Path(str(lib/stem)+suffix))
            else: compile_module(name, src, lib)
            done.add(name)
        visit('Patchelf.Elf.ClassPathSlot')
        names = ['Previous', 'OldBinding'] if label == 'old' else ['Previous', 'Compatibility']
        for name in names:
            shutil.copyfile(here/(name+'.lean'), src/(name+'.lean'))
            compile_module(name, src, lib)
        run([str(a.sdk_bin/'leanchecker'), names[-1]], lib)
        print(json.dumps({'variant': label, 'production_modules': len(done), 'kernel': 'PASS'}))
