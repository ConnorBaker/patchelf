"""Rebuild the pinned comparison, expose the actual closure and check the relocated consumers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
fixtures = runpy.run_path(str(HERE/'fixtures.py'))
ROOT,v,h,sha,run = [fixtures[k] for k in ('ROOT','v','h','sha','run')]
SELECTED = '5d147ccf3513c13fc20c78b6f4af2b4c7f166661'
contract = ROOT/'research/denotation/first-runpath/contract/Definition.lean'
oldbuild = v['compare']
scopes = runpy.run_path(str(HERE.parents[1]/'same-file.py'))['joint']
models = [oldbuild.ELECTION,oldbuild.MODEL,oldbuild.READER,contract]
sdk = oldbuild.SDK


def measures(files):
    return [sum(len(data.splitlines()) for data in files),sum(len(data) for data in files)]


def project(module):
    return subprocess.check_output(['git','-C',ROOT,'show',SELECTED+':editor/'+module.replace('.','/')+'.lean'])


def inventory():
    linked = {}
    def add(module):
        if module in linked: return
        data = linked[module] = project(module)
        for dep in re.findall(rb'^import (Editor\.[\w.]+)',data,re.M):
            add(dep.decode())
    add('Main')
    receipt = json.loads((ROOT/'research/compact-editor/resolution-note/repeat/direct-wire-fold.json').read_bytes())
    assert receipt['commit'] == SELECTED and measures(linked.values())[0] == receipt['cost']['main_closure']
    native = ROOT/'editor/.lake/build/bin/patchelf'
    if native.is_file() and sha(native) == receipt['editor_sha256']:
        response = native.with_suffix('.rsp').read_text().splitlines()
        actual = {s.split('/ir/')[1].removesuffix('.c.o.export"').replace('/','.')
                  for s in response if s.endswith('.c.o.export"')}
        assert actual == set(linked)
    model = {p.stem:p.read_bytes() for p in models+[HERE/'Export.lean']}
    def closure(root):
        out = {}
        def visit(mod):
            if mod in out: return
            src = project(mod) if mod.startswith('Editor.') else model[mod]
            out[mod] = src
            for dep in re.findall(rb'^(?:(?:public|private|meta) )*import ([\w.]+)',src,re.M):
                name = dep.decode()
                if name.startswith('Editor.') or name in model: visit(name)
        visit(root)
        return out
    old,new = map(closure,['Definition','Export'])
    counts = {k:{'project_total':measures(mods.values()),'outside_selected':measures(
              [b for n,b in mods.items() if n not in linked]),'modules':{n:measures([b]) for n,b in mods.items()}}
              for k,mods in [('historical',old),('candidate',new)]}
    probe = (HERE/'Probe.lean').read_bytes()
    base,tail = contract.read_bytes().split(b'def main (args : List String)',1)
    adapter = b'def main (args : List String)'+tail
    extra = [b for n,b in old.items() if n not in linked and n!='Definition']
    counts['matched_query_with_identical_probe'] = {'old':measures(extra+[base,probe]),
                                                     'new':measures([new['Export'],probe])}
    shim = b'import Export\n\nabbrev FirstPathDefinition.observe := VersionedExport.observe\n\n'
    counts['original_driver_and_name'] = {'baseline':measures(extra+[old['Definition']]),
                                          'candidate':measures([new['Export'],shim+adapter])}
    counts['remaining_package_clients_and_driver'] = {'baseline':measures(extra+[old['Definition']]),
                       'candidate':measures(extra+[new['Export'],shim+adapter])}
    counts['comparison_proof'] = measures([(HERE/'Equivalence.lean').read_bytes()])
    counts['both_reader_adapter'] = measures([(HERE/'Both.lean').read_bytes()])
    counts['cli_probe'] = measures([probe])
    return counts


def status(work, native, env):
    names = fixtures['files'](work,native)
    subprocess.run(['cc','-shared','-fPIC',HERE.parent/'renamed.c','-ldl','-o',work/'native.so'],check=True)
    rows = {}
    for symbol in ('exported_api','portable_package_api'):
        out = subprocess.check_output(['lean','--run',HERE/'Probe.lean',symbol,*names],cwd=work,env=env,text=True)
        rows[symbol] = {file:fields for file,*fields in (line.split('\t') for line in out.splitlines())}
        assert set(rows[symbol])==set(names)
    both = env | {'EXPORT_INPUTS':':'.join(names)}
    subprocess.run(['lean','-DwarningAsError=true',HERE/'Both.lean'],cwd=work,env=both,check=True)
    native = {}
    for name in ('vexe-lld','upstream-edited','callback-edited','version-one','version-two','no-sections',
                 'renamed-original','renamed-callback','callback-before-rename','two-exports','variant-pcs'):
        proc = run(work/name,env=h['FIXED']|{'RENAMED_EXPORT':'portable_package_api','LD_PRELOAD':str(work/'native.so')})
        answer = proc.stdout.decode().splitlines()
        assert answer[-1]=='42'
        for symbol in rows:
            result = rows[symbol][name]
            if result[0]=='ok':
                assert f'{symbol}@{result[2]}=42' in answer
            elif name not in ('two-exports','variant-pcs'):
                assert [line for line in answer if line.startswith(symbol+'@') and not line.endswith('=-1')]==[]
        native[name] = answer
    assert rows['exported_api']['version-one'][2] == 'MYAPP_1.0' and rows['exported_api']['version-two'][2] == 'MYAPP_2.0'
    assert rows['exported_api']['vexe-lld'] == rows['exported_api']['no-sections'] == rows['exported_api']['callback-edited'] == rows['exported_api']['upstream-edited']
    assert rows['exported_api']['two-exports'][0]=='error' and 'exported_api@MYAPP_1.0=42' in native['two-exports']
    assert rows['exported_api']['variant-pcs'] == ['error','expected global default defined function']
    assert 'exported_api@MYAPP_1.0=42' in native['variant-pcs']
    for name in ('duplicate-versym','missing-verdef'): assert rows['exported_api'][name]==['error','missing or duplicate dynamic tag']
    for name in ('duplicate-dynamic','missing-dynamic'): assert rows['exported_api'][name]==['error','ambiguous PT_DYNAMIC']
    assert rows['exported_api']['duplicate-definition']==['error','missing or duplicate version index']
    sizes=runpy.run_path(str(HERE/'shared.py'))['check'](work/'shared-reader',work,contract,models,env)
    return {'calling_convention':fixtures['convention'](work),'shared_clients':sizes,'lean':rows,'glibc':native,'files':{n:sha(work/n) for n in names},'upstream_native':sha(work/'upstream')}


def trial(work,native=None):
    if native is None:
        native=scopes['package']['build_pinned'](work,scopes['pin']['source'])
    assert sha(native)==scopes['pin']['native']
    oldbuild.RELEASE=SELECTED
    env,closure=oldbuild.compile_reader(work)
    for src in (contract,HERE/'Export.lean',HERE/'Equivalence.lean'):
        dst=work/src.name
        shutil.copyfile(src,dst)
        subprocess.run(['lean','-DwarningAsError=true','-o',dst.with_suffix('.olean'),dst.name],cwd=work,env=env,check=True)
    subprocess.run(['leanchecker','--fresh','Equivalence'],cwd=work,env=env,check=True)
    return {'selected':SELECTED,'upstream':h['SHA'],'callback':sha(native),'cost':inventory(),
            'reader_sha256':sha(HERE/'Export.lean'),'historical_reader_sha256':sha(contract),
            'package':status(work,native,env)}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--callback',type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix='patchelf-export-') as tmp:
        print(json.dumps(trial(Path(tmp),args.callback),indent=2,sort_keys=True))
