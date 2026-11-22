"""Rebuild the read-only proof tier and run the source/geometry constructor."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
FAMILY = HERE.parent.parent
RESEARCH = next(p for p in HERE.parents if p.name == 'research')
REACHED = FAMILY/'reached-byte'
STORAGE = FAMILY.parent
GEOMETRY = RESEARCH/'production-cli-parity/foreign-official-mips-pages'
MODE = GEOMETRY/'same-spelling-mode'
PREVIOUS = runpy.run_path(str(REACHED/'replay.py'))


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run(cmd, **kwargs):
    return subprocess.run(cmd, check=True, capture_output=True, text=True, **kwargs).stdout.strip()


def replay(lean, prefix, archive, tmp):
    if os.uname().machine != 'aarch64' or os.sysconf('SC_PAGE_SIZE') != 4096:
        raise SystemExit('native controls require AArch64 and 4 KiB pages')
    env = dict(os.environ, PATH=str(lean.parent)+os.pathsep+os.environ['PATH'],
               LEAN_PATH=str(tmp)+os.pathsep+str(prefix))
    count = PREVIOUS['bindings'](lean,prefix)
    sources = [MODE/'Frame.lean', GEOMETRY/'residual-consumers/backing-insertion/source-geometry/field-image/reelection/Headers.lean',
               MODE/'virtual-readback/source/StableView.lean', MODE/'virtual-readback/source/HeaderEnroll.lean',
               HERE.parent/'LoadTail.lean', HERE.parent/'Point.lean']
    sources += [HERE/(n+'.lean') for n in ['EmittedByte','TailFrame','TailRepair','OriginalTail']]
    project_names = set()
    ledger = json.loads(gzip.decompress((STORAGE/'normal-native-d11194a45/main.json.gz').read_bytes()))['modules']
    records = {}
    for original in sources:
        path = tmp/original.name
        shutil.copyfile(original,path)
        run([lean,'-DwarningAsError=true','-o',path.with_suffix('.olean'),path.name],cwd=tmp,env=env)
        deps = run([lean,'--deps',path.name],cwd=tmp,env=env)
        for line in deps.splitlines():
            dep = Path(line)
            if dep.is_relative_to(prefix):
                name = '.'.join(dep.relative_to(prefix).with_suffix('').parts)
                assert name in ledger
                project_names.add(name)
        records[path.stem] = {'source':digest(original),'lines':len(original.read_text().splitlines()),
                              'olean':digest(path.with_suffix('.olean'))}
    def descendants(n):
        return {n}.union(*(descendants(dep) for dep in ledger[n]['direct']))
    # The native ledger projects the actual transitive project cone of these direct imports.
    cone = set().union(*(descendants(n) for n in sorted(project_names)))
    audit = run([lean,'-DwarningAsError=true',HERE/'Audit.lean'],cwd=tmp,env=env)
    run([lean.parent/'leanchecker','OriginalTail'],cwd=tmp,env=env)
    editor = tmp/'patchelf'
    with editor.open('wb') as f:
        subprocess.run(['zstd','-qdc',archive],stdout=f,check=True)
    assert digest(editor) == PREVIOUS['NATIVE']
    editor.chmod(0o700)
    fs = tmp/'inputs'
    fs.mkdir()
    runpy.run_path(str(STORAGE/'cases.py'))['make'](fs)
    src = tmp/'original'
    b = bytearray((fs/'width96').read_bytes())
    assert b[304]==1
    b[304]=0
    src.write_bytes(b)
    req = PREVIOUS['REQ']
    for op in ['add-needed','set-rpath']:
        run([editor,'--'+op,req,'--output',tmp/op,src])
    (tmp/'add-layout').write_bytes(PREVIOUS['add_layout'](b,(tmp/'add-needed').read_bytes(),(tmp/'set-rpath').read_bytes(),req))
    fresh = bytearray((tmp/'set-rpath').read_bytes())
    old_dir, = struct.unpack_from('<Q',b,40)
    new_dir, = struct.unpack_from('<Q',fresh,40)
    stride,count = struct.unpack_from('<HH',fresh,58)
    size=stride*count
    fresh[old_dir:old_dir+size] = fresh[new_dir:new_dir+size]
    struct.pack_into('<Q',fresh,40,old_dir)
    (tmp/'conflicted-directory').write_bytes(fresh)
    (tmp/'compatible-directory').write_bytes(b.replace(b'libsample.so',b'libsimple.so'))
    root = json.loads((HERE.parent/'native-frame.json').read_bytes())
    assert digest(src)==root['source']
    cases = {'set-rpath':root['outputs']['set-rpath-entire']['output'],
             'add-layout':root['outputs']['add-needed-entire']['output'],
             'compatible-directory':root['liveDirectoryControl']['agreeingDirectorySoname'],
             'conflicted-directory':'section header bytes conflict',
             'add-needed':'incompatible file and zero values in original LOAD interval'}
    results={}
    for case,expected in cases.items():
        output=tmp/(case+'.out')
        p=subprocess.run([lean,'--run',HERE/'Run.lean',src,tmp/case,output],env=env,capture_output=True,text=True)
        result={'inputGeometry':digest(tmp/case),'status':p.returncode,'diagnostic':p.stderr.strip()}
        if len(expected)==64:
            assert p.returncode==0 and digest(output)==expected
            result['output']=digest(output)
        else:
            assert p.returncode!=0 and expected in p.stderr and not output.exists()
        results[case]=result
    return {'registeredNative':PREVIOUS['NATIVE'],'verifiedPrefixModules':count,
            'productConeMembers':sorted(cone),'productConeLines':sum(len((prefix/Path(n.replace('.','/')+'.lean')).read_text().splitlines()) for n in cone),
            'proofTier':records,'kernel':'OriginalTail','audit':audit,'original':digest(src),'cases':results}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ['lean','prefix','archive']:
        parser.add_argument(arg,type=Path)
    a=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-interval-repair-') as tmp:
        print(json.dumps(replay(a.lean.resolve(),a.prefix.resolve(),a.archive.resolve(),Path(tmp)),indent=2))
