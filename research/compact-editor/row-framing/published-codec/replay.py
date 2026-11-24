"""Rebuild the concrete library integration on the pinned aarch64-linux-gnu SDK."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import io
import json
import os
import shutil
import subprocess as sp
import sys
import tarfile

here = Path(__file__).resolve().parent
receipt = json.loads((here/'receipt.json').read_text())
repo = Path(sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())

def run(argv, cwd, capture=False, ok=True):
    return sp.run(argv, cwd=cwd, capture_output=capture, text=True, check=ok)

def clone(src, revision, output):
    run(['git','init','-q',output], output.parent)
    run(['git','-C',output,'fetch','-q','--depth','1',src,revision], output.parent)
    run(['git','-C',output,'checkout','-q','FETCH_HEAD'], output.parent)

def verify(d):
    payload = sp.check_output(['git','-C',repo,'archive',receipt['selected'],'editor'])
    with tarfile.open(fileobj=io.BytesIO(payload)) as archive:
        archive.extractall(d,filter='data')
    clone('https://github.com/Lean-zh/binary', receipt['binary'], d/'binary')
    edit = d/'editor'
    exe = edit/'.lake/build/bin/patchelf'
    wire = edit/'Editor/WirePair.lean'
    dynamic = edit/'Editor/Dynamic.lean'
    def patch(file):
        run(['git','apply','--no-index',here/file],d)
    for name in ['selected','derived','meta','manual']:
        if name == 'derived':
            with (edit/'lakefile.lean').open('a') as f:
                f.write('\nrequire binary from "../binary"\n')
            run(['lake','update','binary'],edit)
            patch('consumer.patch')
            shared = dynamic.read_text()
        if name != 'selected':
            shutil.copyfile(here/'WirePair.lean',wire)
            dynamic.write_text(shared)
        if name == 'manual':
            patch('manual.patch')
        if name == 'meta':
            patch('meta.patch')
            dynamic.write_text(shared.replace('WirePair.codec f)', 'WirePair.codec f.wide f.big)')
                .replace('WirePair.size,List.length_cons','WirePair.size,Header.Format.width,Header.Format.pick,List.length_cons'))
        run(['lake','build','patchelf'],edit)
        record = receipt['variants'][name]
        assert sha256(exe.read_bytes()).hexdigest() == record['native_sha256'], name
        modules = run(['lake','env','lean','--run',here/'Graph.lean','Main'],edit,True).stdout.splitlines()
        assert len(set(modules)) == record['imported_modules'], (name,len(set(modules)))
        if name == 'selected':
            shutil.copy2(exe, d/'selected')
            continue
        values = run([sys.executable,'-B',here/'rows.py',edit,d/'selected',exe,d/name],d,True)
        assert json.loads(values.stdout) == receipt['cases']
        if name != 'meta':
            run(['lake','env','lean','-DwarningAsError=true',here/'CodecLaw.lean'],edit)
        old = run(['lake','env','lean','Editor/DynamicWire.lean'], edit,True,False)
        assert old.returncode and 'simp` made no progress' in old.stdout+old.stderr
    ksy = d/'kaitai'
    clone('https://github.com/lojo/kaitai-parser',receipt['kaitai'],ksy)
    run(['lake','build'],ksy)
    tool = ksy/'.lake/build/bin/ksy-parser'
    author_format = f"https://raw.githubusercontent.com/kaitai-io/kaitai_struct_formats/{receipt['schema']}/executable/elf.ksy"
    sp.run(['curl','-fsS',author_format,'-o',d/'elf.ksy'],check=True)
    assert sha256((d/'elf.ksy').read_bytes()).hexdigest() == receipt['schema_sha256']
    official = run([tool,d/'elf.ksy','--emit-source'],ksy,True,False)
    assert official.returncode == 1 and "an 'enum:' field needs an integer 'type:'" in official.stdout+official.stderr
    generated = run([tool,'examples/elf.ksy','--emit-source'],ksy,True).stdout
    probe = d/'Example.lean'
    probe.write_text('import KsyParser.Runtime\n'+generated+'\n'+(here/'ksy-main.inc').read_text())
    cases = [d/'derived'/name/'source.so' for name in receipt['ksy_rows']]
    observed = run(['lake','env','lean','--run',probe,*cases],ksy,True).stdout.splitlines()
    assert [s.split('source.so ')[1] for s in observed] == list(receipt['ksy_rows'].values())

with TemporaryDirectory(prefix='elf-row-codec-release.') as path:
    verify(Path(path))
