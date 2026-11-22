"""Exercise the same set of source files, Nix candidate and actual enrolled program reads."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shlex
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = Path(subprocess.check_output(['git', '-C', HERE, 'rev-parse', '--show-toplevel'], text=True).strip())
RUNTIME_PATH = REPO / 'research/production-cli-parity/runtime-path-stop'
SDK_PIN = HERE.parents[2] / 'bindings.json.gz'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def packed(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def replay(sdk, flat, upstream, scanner, register):
    pin = packed(SDK_PIN)
    assert sha(sdk / 'lean') == pin['sdk']
    assert sha(upstream) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    evidence = HERE.parent/'ordinary-source/parent-vm.json.gz'
    if evidence.is_file():
        rebuilt = packed(evidence)
    else:
        blob = 'ad3fa3ba271d3a031c79af2a8cbc2b42a98b7879:'+str(evidence.relative_to(REPO))
        rebuilt = json.loads(gzip.decompress(subprocess.check_output(['git','-C',REPO,'show',blob])))
    assert rebuilt['source'] == pin['source']
    assert set(rebuilt['facets']) == set(pin['modules'])
    facets = {n: {ext: sha(flat / (n.replace('.', '/') + ext)) for ext in m['facets']}
              for n, m in pin['modules'].items()}
    historical = {n: m['facets'] for n, m in pin['modules'].items()}
    assert facets in [rebuilt['facets'], historical]
    for n, m in pin['modules'].items():
        cli = n.startswith('Cli.')
        git = REPO / 'lean/.lake/packages/Cli' if cli else REPO
        path = ('' if cli else 'lean/') + n.replace('.', '/') + '.lean'
        rev = pin['Cli'] if cli else pin['source']
        src = subprocess.check_output(['git','-C',git,'show',rev+':'+path])
        assert hashlib.sha256(src).hexdigest() == m['source']
    with tempfile.TemporaryDirectory(prefix='patchelf-registered-hash-replay-') as wd:
        w = Path(wd)
        def command(*args):
            subprocess.run(args, cwd=w, check=True)
        subprocess.run(['python3', HERE / 'make.py', w], cwd=REPO, check=True)
        command('cc', '-Wall', '-Werror', HERE / 'client.c', '-ldl', '-o', w / 'client')
        command('cc', RUNTIME_PATH / 'public-symbol-choice/mapped-paths/path.c', '-ldl', '-o', w / 'path-reader')
        shutil.copyfile(scanner, w / 'scan')
        (w / 'scan').chmod(0o755)
        shutil.copyfile(HERE.parent / 'Bits.lean', w / 'Bits.lean')
        runpy.run_path(str(HERE.parent/'inputs.py'))['sources'](REPO, w)
        source = w / 'ReadSlot.lean'
        source.write_text(source.read_text().replace('import Fitted\n','import Patchelf.CLI.Flags\n'))
        shutil.copyfile(HERE / 'Edit.lean', w / 'Edit.lean')
        runner = w / 'run'
        runner.write_text('#!/bin/sh\nset -eu\ncd '+shlex.quote(str(w))+'\nexport LEAN_PATH='
                          +shlex.quote(str(w)+':'+str(flat))+'\nexec '
                          +shlex.quote(str(sdk/'lean'))+' --root=. -DwarningAsError=true -DmaxHeartbeats=200000 "$@"\n')
        runner.chmod(0o755)
        for module in ['Bits','ReadSlot','Edit']:
            command(runner, '-o', module+'.olean', module+'.lean')
        env = os.environ | {'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(w)+':'+str(flat)}
        subprocess.run([sdk/'leanchecker', 'Edit','Bits'], env=env, cwd=w, check=True)
        command('python3', HERE/'cases.py', w, upstream)
        command('python3', HERE/'sweep.py', w)
        names = ['geometry','out','sweep']
        if register:
            command('python3', HERE/'register.py', w, REPO)
            names.append('registered')
        return {n:json.loads((w/(n+'.json')).read_text()) for n in names}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ['sdk','flat','upstream','scanner']:
        cli.add_argument(arg,type=Path)
    cli.add_argument('--register',action='store_true',help='build and query the twelve unrooted Nix derivations')
    cli.add_argument('--record',action='store_true')
    args = cli.parse_args()
    result = replay(args.sdk.resolve(),args.flat.resolve(),args.upstream.resolve(),args.scanner.resolve(),args.register)
    archive = HERE/'verified.json.gz'
    if args.record:
        assert args.register
        archive.write_bytes(gzip.compress(json.dumps(result,sort_keys=True,indent=2).encode(),mtime=0))
    else:
        expected = packed(archive)
        for name, rows in result.items():
            assert rows == expected[name], name
    print('Verified',len(result['out']),'selected comparisons and',result['sweep']['assignments'],'distinct assignments')
