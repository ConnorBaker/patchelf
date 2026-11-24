"""Rebuild the proof-only comparison on the authenticated direct product."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import runpy
import shutil
import subprocess as sp
import tarfile

HERE = Path(__file__).resolve().parent
DIRECT = HERE.parent / 'direct-product'
RECEIPT = json.loads((DIRECT / 'release.json').read_text())
ROOT = Path(sp.check_output(['git', '-C', HERE, 'rev-parse', '--show-toplevel'], text=True).strip())
NAMES = 'Complete File Finish OneInput Public Slot SourceFile'.split()


def check_packages(w, cli, lean):
    fixture = runpy.run_path(str(HERE.parents[1] / 'independent.py'))
    originals = dict(fixture['prepare'](w))
    shutil.copytree(w / 'otherABI.so', w / 'z')
    files = [originals['bfd'], originals['gold-stripped']]
    renamed = w / 'renamed.so'
    sp.run(['objcopy', '--rename-section', '.dynamic=.xynamic', files[0], renamed], check=True)
    transcript = sp.check_output(['lean', HERE / 'PairCase.lean'], text=True,
        cwd=w, env={**lean, 'PAIR_FILES': ':'.join(map(str, [*files, renamed]))})
    assert transcript.splitlines() == ['(true, (true, (false, false)))',
        'Numeric writes overlap changed string bytes: false'] * 2 + ['(false, (true, (false, false)))']
    path = ['--set-rpath', '$ORIGIN/z']
    needed = ['--replace-needed', 'source-data.so', 'otherABI.so']
    def effect(src, args, name):
        file = w / name
        shutil.copyfile(src, file)
        sp.run([cli, *args, file], check=True)
        return file
    for src in files:
        assert fixture['probe'](src).stdout == '31 107\n'
        for request, suffix in [(path, 'path'), (needed, 'needed')]:
            actual = effect(src, request, 'single')
            assert actual.read_bytes() == Path(str(src) + '.' + suffix).read_bytes()
        overlaid = Path(str(src) + '.overlaid')
        assert fixture['inspect'](overlaid)[1] == (b'$ORIGIN/z', b'z', b'z')
        assert 'z: cannot open shared object file' in fixture['probe'](overlaid).stderr
        for first, second in [(path, needed), (needed, path)]:
            final = effect(effect(src, first, 'first'), second, 'last')
            assert fixture['probe'](final).stdout == '79 107\n'
        final = effect(src, [*needed, *path], 'compound')
        assert fixture['inspect'](final)[1] == (b'$ORIGIN/z', b'otherABI.so', b'otherABI.so')
        assert fixture['probe'](final).stdout == '79 107\n'
    for args in [path, ['--print-rpath'], ['--print-needed']]:
        before = renamed.read_bytes()
        err = sp.run([cli, *args, renamed],capture_output=True)
        assert err.returncode == 1 and b"cannot find section '.dynamic'" in err.stderr
        assert renamed.read_bytes() == before
    assert fixture['probe'](effect(renamed, needed, 'replaced')).stdout == '79 107\n'
    print(transcript, end='')


def verify(w, ed):
    work = w / 'proof'
    work.mkdir()
    for p in (ed / 'proofs').glob('*.lean'):
        shutil.copyfile(p, work / p.name)
    sp.run(['patch', '-p1', '-i', HERE / 'local.patch'], cwd=work, check=True)
    for name in ['StoredCommand', 'JoinedAudit']:
        shutil.copyfile(HERE / (name + '.lean'), work / (name + '.lean'))
    paths = [work, ed / '.lake/build/lib/lean', ed / 'proofs/.lake/build/lib/lean',
             ed / 'proofs/.lake/packages/batteries/.lake/build/lib/lean']
    env = {**os.environ, 'LEAN_PATH': ':'.join(map(str, paths))}
    impacted = {}
    def compile_module(name):
        if name in impacted:
            return impacted[name]
        p = work / (name + '.lean')
        if not p.exists():
            return False
        parents = [compile_module(d) for line in p.read_text().splitlines() if line.startswith('import ')
                   for d in line.split()[1:]]
        active = name in [*NAMES, 'StoredCommand', 'JoinedAudit'] or any(parents)
        if active:
            sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=1500000','-o',name+'.olean',p.name], cwd=work, env=env, check=True)
        impacted[name] = active
        return active
    compile_module('JoinedAudit')
    original = (ed / 'proofs/Slot.lean').read_text().split('\ndef qualify (', 1)[1].rsplit('end Fit', 1)[0]
    comparison = (HERE / 'projection.inc').read_text().replace('-- ORIGINAL-QUALIFIER',
        'private def oldQualify (' + original.rstrip())
    (work / 'OriginalQualify.lean').write_text(comparison)
    sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=1500000','-o','OriginalQualify.olean','OriginalQualify.lean'],
           cwd=work, env=env, check=True)
    sp.run(['leanchecker','--fresh','OriginalQualify'], cwd=work, env=env, check=True)
    sp.run(['leanchecker','--fresh','JoinedAudit'], cwd=work, env=env, check=True)
    check_packages(w, ed / '.lake/build/bin/patchelf', env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--editor', type=Path, help='previously built complete direct release')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='patchelf-joint-meaning-') as tmp:
        w = Path(tmp)
        index = {**os.environ, 'GIT_INDEX_FILE': str(w/'index')}
        def git(*args, **kw):
            return sp.run(['git', *args], cwd=ROOT, env=index, check=True, **kw)
        git('read-tree','a7b8573cc3bb3e72585e1ce06b0486a1eea4fb6c')
        git('apply','--cached',DIRECT/'direct.patch')
        tree = git('write-tree',capture_output=True,text=True).stdout.strip()
        assert tree == RECEIPT['distribution']
        ed = (args.editor or (w/'editor')).resolve()
        if args.editor is None:
            archive = w/'src.tar'
            git('archive','-o',archive,tree,'editor')
            with tarfile.open(archive) as src:
                src.extractall(w,filter='data')
            sp.run(['./proofs/check'],cwd=ed,check=True)
            sp.run(['lake','build','patchelf'],cwd=ed,check=True)
        library = runpy.run_path(str(ROOT/'research/compact-editor/resolution-note/repeat/direct_release.py'))
        for k,v in library['measurements'](ed,tree).items():
            assert v == RECEIPT[k], k
        verify(w,ed)

if __name__ == '__main__':
    main()
