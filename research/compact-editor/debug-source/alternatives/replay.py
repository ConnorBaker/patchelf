#!/usr/bin/env python3
"""Check both DEBUG implementations on the same product sources and exact proof obligations."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = 'da16ea5772f1754aa837557273ecbf7d6d8436c9'
PROOF = '9b1cbabe852d11c035b3475c9fe477c4569d8964'
MODULES = ['Header', 'StringPool', 'Versions', 'Section', 'Dynamic', 'DynamicPrefixProof']


def source(revision, name):
    return subprocess.check_output(['git', '-C', ROOT, 'show', f'{revision}:editor/Editor/{name}.lean'])


def replay(d, native):
    editor = d/'editor'
    modules = editor/'Editor'
    modules.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(editor))
    def build(name):
        p = 'Editor/'+name
        subprocess.run(['lean', '-DwarningAsError=true', '-o', p+'.olean', p+'.lean'],
                       cwd=editor, env=env, check=True)

    original = source(BASE, 'Dynamic')
    assert hashlib.sha256(original).hexdigest() == '927cf7c3a0da099e19335228d3c181c12d7cab9078dd1ed2aea04e11d637881c'
    for name in MODULES[:4]:
        (modules/(name+'.lean')).write_bytes(source(BASE, name))
        build(name)

    if native:
        files = subprocess.check_output(['git','-C',ROOT,'ls-tree','-r','--name-only',BASE,'editor'],text=True)
        for path in files.splitlines():
            if path.startswith('editor/tests/') or not path.endswith(('.lean','.c','lean-toolchain','.json')):
                continue
            dest = d/path
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(subprocess.check_output(['git','-C',ROOT,'show',BASE+':'+path]))
        native_deliveries = []
    for label in ['direct', 'typed']:
        product = modules/'Dynamic.lean'
        product.write_bytes(original)
        proof = modules/'DynamicPrefixProof.lean'
        proof.write_bytes(source(PROOF, 'DynamicPrefixProof'))
        subprocess.run(['patch','-s','--fuzz=0','-p1','-i',HERE/(label+'.patch')], cwd=d, check=True)
        print(label, 'Dynamic', len(product.read_bytes().splitlines()), 'optional proof',
              len(proof.read_bytes().splitlines()), flush=True)
        if native:
            subprocess.run(['lake','build','patchelf'],cwd=editor,check=True)
            binary = editor/'.lake/build/bin/patchelf'
            print(label, 'native bytes', binary.stat().st_size, 'sha256', hashlib.sha256(binary.read_bytes()).hexdigest(), flush=True)
            fixture = d/'source.so'
            subprocess.run(['cc','-nostdlib','-shared','-fPIC','-fuse-ld=bfd','-x','c','-','-o',fixture],
                           input=b'int value(void){return 37;}\n',check=True)
            out = d/'edited.so'
            subprocess.run([binary,'--add-debug-tag','--output',out,fixture],check=True)
            assert out.read_bytes() != fixture.read_bytes()
            subprocess.run([binary,'--add-debug-tag','--output',fixture,out],check=True)
            assert out.read_bytes() == fixture.read_bytes()
            native_deliveries.append(out.read_bytes())
        build('Dynamic')
        build('DynamicPrefixProof')
        subprocess.run(['leanchecker','--fresh','Editor.DynamicPrefixProof'], cwd=editor, env=env, check=True)

    if native:
        assert native_deliveries[0] == native_deliveries[1]
    before = original.decode()
    start, end = before.index('def addDebug ('), before.index('theorem debug_present {')
    frozen = before[start:end].replace('def addDebug (', 'private def frozenDebug (')
    code = product.read_text()
    marker = code.index('theorem debug_present {')
    product.write_text(code[:marker]+frozen+(HERE/'same_debug.lean.inc').read_text()+'\n'+code[marker:])
    build('Dynamic')
    subprocess.run(['leanchecker','--fresh','Editor.Dynamic'], cwd=editor, env=env, check=True)
    audit = subprocess.check_output(['lean','--stdin'],cwd=editor,env=env,text=True,
        input='import Editor.Dynamic\n#print axioms Editor.Dynamic.same_debug\n')
    print(audit.strip())
    assert 'sorryAx' not in audit and 'same_debug' in audit


if __name__ == '__main__':
    assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in subprocess.check_output(['lean','--version'],text=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native', action='store_true', help='also link both ordinary commands and compare their emitted DSO')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='compact-debug-alternatives-') as scratch:
        replay(Path(scratch), args.native)
