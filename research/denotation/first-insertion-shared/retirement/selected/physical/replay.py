"""Cold build and kernel-check the selected-source change, then execute the relocatable packages."""
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FAMILY = HERE.parents[2]
ROOT = FAMILY.parents[2]
RELEASE = '5d147ccf3513c13fc20c78b6f4af2b4c7f166661'
BINARY = '6d44a4884820132daff20cdde1b2fe2c67951884a3ce9f557ade465aef28e933'
package = runpy.run_path(str(HERE/'package.py'))
master = runpy.run_path(str(ROOT/'research/denotation/first-runpath/bootstrap/replay.py'))
tools = runpy.run_path(str(HERE.parent/'replay.py'))
call, sha = tools['call'], package['sha']


def upstream(work):
    ref = json.loads(gzip.decompress(master['RECEIPT'].read_bytes()))['subjects']['reference']
    for name, expected in ref['sources'].items():
        output = work/name
        output.write_bytes(master['run']('git','show',ref['commit']+':src/'+name,cwd=ROOT).stdout)
        assert sha(output) == expected
    master['run'](*ref['compile'],cwd=work)
    path = work/'patchelf'
    assert sha(path) == ref['editor_sha256']
    return path,ref['commit']


def build(work):
    extract = tools['extract']
    extract.__globals__['SOURCE'] = RELEASE
    editor = extract(work)
    call(['patch','-s','-p1','-i',HERE/'preserve.patch'],editor)
    call(['lake','build','patchelf'],editor)
    call([sys.executable,'-B',FAMILY/'meaning/audit.py',editor],ROOT)
    shutil.copyfile(FAMILY/'meaning/FreePrefix.lean',work/'FreePrefix.lean')
    call(['patch','-s','-p1','-i',HERE/'qualifier.patch'],work)
    env = tools['ENV'] | {'LEAN_PATH':os.pathsep.join(map(str,[work,editor/'.lake/build/lib/lean',
            editor/'proofs/.lake/build/lib/lean',editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean']))}
    shutil.copyfile(HERE/'Observers.lean',work/'Observers.lean')
    call(['lean','-o','Observers.olean','Observers.lean'],work,env)
    call(['leanchecker','--fresh','Observers'],work,env)
    call(['lean','-o','FreePrefix.olean','FreePrefix.lean'],work,env)
    call(['leanchecker','--fresh','FreePrefix'],work,env)


def resources(work, recorded):
    """Run each nearest-window source qualifier on the very same pre-edit executables."""
    probe = work/'resource-inputs'
    probe.mkdir()
    original = work/'gnu-spare-0-no-sort-False/original/client'
    labels = ('affine','zero','below','boundary')
    for label in labels:
        expected = recorded[label]
        data = bytearray(original.read_bytes())
        off,_ = package['header'](data)[expected['input']['row']]
        struct.pack_into('<Q',data,off+24,expected['input']['pa'])
        (probe/label).write_bytes(data)
        assert sha(probe/label) == expected['source']
    rows = {}
    for name, editor, module in [('selected',ROOT/'editor',FAMILY/'meaning/FreePrefix.lean'),
                                  ('candidate',work/'editor',work/'FreePrefix.lean')]:
        paths = [editor/'.lake/build/lib/lean',editor/'proofs/.lake/build/lib/lean',
                 editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean']
        env = tools['ENV'] | {'LEAN_PATH':os.pathsep.join(map(str,paths))}
        out = subprocess.check_output(['lean','--run',module,*labels],cwd=probe,env=env,text=True)
        rows[name] = dict(zip(labels,out.splitlines(),strict=True))
        for label,row in rows[name].items():
            expected = '(64648, 416, true, true, some 64648)'
            if name == 'selected' and label in ('zero','below'):
                expected = '(64648, 416, true, false, none)'
            assert row == expected
    return rows


def compare(work):
    ref,rev = upstream(work)
    selected = ROOT/'editor/.lake/build/bin/patchelf'
    assert sha(selected) == BINARY
    candidate = work/'editor/.lake/build/bin/patchelf'
    bins = dict(selected=selected,candidate=candidate,upstream=ref)
    result = {}
    for spare,order in ((0,False),(0,True),(1,False),(1,True)):
        sub = work/f'gnu-spare-{spare}-no-sort-{order}'
        sub.mkdir()
        result[sub.name] = package['compare'](sub,bins,spare,order)
    library = work/'dso-package'
    library.mkdir()
    libraries = runpy.run_path(str(HERE/'library.py'))['compare']
    dsos = libraries(library,bins)
    unsorted = work/'dso-no-sort'
    unsorted.mkdir()
    no_sort_dsos = libraries(unsorted,bins,True)
    no_relro = work/'gnu-no-relro'
    no_relro.mkdir()
    extra = package['compare'](no_relro,{k:v for k,v in bins.items() if k != 'upstream'},linker=['-Wl,-z,norelro'])
    assert all('error' in row[k] for row in extra.values() for k in ('selected','candidate'))
    def measure(file):
        return [len(file.read_bytes().splitlines()),file.stat().st_size]
    cost = runpy.run_path(str(FAMILY/'meaning/page-access.py'))['cost']
    return dict(release=RELEASE,upstream=rev,executables={k:sha(v) for k,v in bins.items()},
        cost={k:cost(v) for k,v in bins.items() if k!='upstream'},
        placement_resource_rows=resources(work,result["gnu-spare-0-no-sort-False"]),
        placement_proof=dict(prior=measure(FAMILY/'meaning/FreePrefix.lean'),candidate=measure(work/'FreePrefix.lean')),
        patches={p:sha(HERE/p) for p in ('preserve.patch','qualifier.patch')},packages=result,
        no_relro_executables=extra,libraries=dsos,no_sort_libraries=no_sort_dsos,reader_law=measure(HERE/'Observers.lean'))


if __name__ == '__main__':
    with TemporaryDirectory(prefix='patchelf-physical-') as tmp:
        work = Path(tmp)
        build(work)
        report = compare(work)
        print(json.dumps(report,indent=2,sort_keys=True))
