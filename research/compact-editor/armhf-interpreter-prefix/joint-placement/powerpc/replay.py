"""Compile the frozen ELF interpreter and run the registered PowerPC package cases."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = 'c8b905da8ac1dac9d56e61072c52fb2562213d92'
UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
MODULES = ['Header','StringPool','Section','Versions','Output','Stack','SearchPath',
           'Dynamic','Interpreter','DynamicPrefixProof']


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ('lean','baseline','upstream','qemu','ld','libc'):
        p.add_argument('--'+arg, type=Path, required=True)
    a = p.parse_args()
    repo = Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
    sdk = a.lean.resolve().parent.parent
    with tempfile.TemporaryDirectory(prefix='elf-ppc32-') as work:
        d = Path(work)
        src = d/'editor'
        (src/'Editor').mkdir(parents=True)
        def fetch(rev, name):
            return subprocess.check_output(['git','-C',repo,'show',f'{rev}:{name}'])
        env = dict(os.environ, LEAN_PATH=str(src))
        def run(cmd):
            subprocess.run(list(map(str,cmd)),cwd=src,env=env,check=True)
        for name in ['Editor/'+m+'.lean' for m in MODULES] + ['Main.lean','Editor/output.c']:
            (src/name).write_bytes(fetch(BASE, 'editor/'+name))
        run(['patch','-s','-p2','-i',HERE/'secure.patch'])
        def compile(name, gen=False):
            cmd = [a.lean,'-DwarningAsError=true','-DmaxHeartbeats=200000']
            if gen:
                cmd += ['-c','Output.c']
            run([*cmd,'-o',name+'.olean',name+'.lean'])
        for name in MODULES:
            compile('Editor/'+name, name=='Output')
        compile('Main')
        run(['cc','-fPIC','-shared','-I'+str(sdk/'include'),'Output.c','Editor/output.c','-o','output.so'])
        def wrapper(path):
            path.write_text('#!/bin/sh\nexport LEAN_PATH='+shlex.quote(str(src))+'\nexec '+
                shlex.join(list(map(str,[a.lean,'--load-dynlib='+str(src/'output.so'),'--run',src/'Main.lean'])))+' "$@"\n')
            path.chmod(0o755)
        wrapper(d/'selected')
        fixtures = d/'fixtures'
        fixtures.mkdir()
        for name in ('no-rpath-powerpc','no-rpath-pie-powerpc'):
            (fixtures/name).write_bytes(fetch(UPSTREAM,'tests/no-rpath-prebuild/'+name))
        fields = ['--baseline',a.baseline,'--upstream',a.upstream,'--qemu',a.qemu,'--ld',a.ld,
                  '--libc',a.libc,'--fixtures',fixtures]
        # Isolate only the comparison that actually depends on this ablated field.
        # Each variant retains its own interpreter imports.
        import shutil
        selected = src
        ablated = d/'ablation'
        shutil.copytree(src,ablated)
        dyn = ablated/'Editor/Dynamic.lean'
        text = dyn.read_text()
        old = '[⟨got+4,8⟩,⟨plt,4*n⟩]'
        assert text.count(old)==1
        dyn.write_text(text.replace(old,'[]'))
        src = ablated
        env['LEAN_PATH'] = str(src)
        for name in ('Editor/Dynamic','Editor/Interpreter','Main'):
            compile(name)
        wrapper(d/'without-implicit-writes')
        src = d/'order-blind'
        shutil.copytree(selected,src)
        env['LEAN_PATH'] = str(src)
        dyn = src/'Editor/Dynamic.lean'
        text = dyn.read_text()
        start = text.index('  if machine == 20 && !rel.destinations.isEmpty then')
        end = text.index('  return ⟨packed.ranges',start)
        dyn.write_text(text[:start]+text[end:])
        for name in ('Editor/Dynamic','Editor/Interpreter','Main'):
            compile(name)
        wrapper(d/'without-source-separation')
        run([sys.executable,'-B',HERE/'cases.py','--editor',d/'selected',
             '--order-blind',d/'without-source-separation',
             '--ablation',d/'without-implicit-writes',*fields])
if __name__ == '__main__':
    main()
