"""Check exact first-BUILD migration against an already-built union, without native code.

Pass existing-page.py's WORK/project/offer.setup.json, or the union's ordinary
theory/.lake/build/ir/ReplacementCmd.setup.json. The pinned SDK comes from the
selected Lake build trace. All generated source and .olean files are temporary.
"""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import re
import shlex
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVISION = '5b49dbd567f42e27932fa46df4dcc4bf5123c38f'
CACHE = 'theory/ElfTheory/CacheBuild.lean'


def historical(name):
    return sp.check_output(['git', 'show', f'{REVISION}:{name}'], cwd=ROOT, text=True)


def declaration(source, name):
    return re.search(rf'^def {re.escape(name)} .*?(?=^\S|\Z)', source, re.M | re.S).group().rstrip()


def snapshots(work, union):
    former = historical(CACHE)
    register = declaration(historical('editor/Editor/ResolutionRegister.lean'), 'registration')
    source = work / CACHE
    source.parent.mkdir(parents=True)
    source.write_text(former)
    patch = gzip.decompress((HERE / 'common-note.patch.gz').read_bytes()).decode()
    hunk = next(h for h in patch.split('--- a/')[1:] if h.startswith(CACHE+'\n'))
    sp.run(['patch', '-s', '-p1'], cwd=work, text=True, input='--- a/'+hunk, check=True)
    common = source.read_text()
    assert sha256(common.encode()).hexdigest() == 'ead670c6c11c2ff49f864f3bb97d0f9368ca51bc8914298b28bbce2af5b355a0'
    assert sha256(union.encode()).hexdigest() == '409370f6028aa09e46c717a8c034b92b571da66e79594727a9edbb2241a9a7c8'
    assert common.replace(declaration(common,'resources?'), '') == union.replace(declaration(union,'resources?'), '')
    for name in ('inputs', 'offers', 'room', 'requested', 'names', 'publish', 'build'):
        assert declaration(former, name) == declaration(common, name)
    chunks = ['import ElfTheory.CacheBuild']
    for group, text, extra, names in [
        ('Previous', former, [register, 'theorem old_registration : @registration = @Editor.ResolutionNote.registration := rfl'], ('first', 'publish')),
        ('Common', common, [], ('resources?', 'first', 'publish'))]:
        ns = 'ElfTheory.CacheBuild.'+group
        chunks.append('namespace '+ns+'\nopen Editor Editor.Header ResolutionNote ElfTheory')
        chunks.extend(extra + [declaration(text, name) for name in names])
        chunks.append('end '+ns)
    path = work / 'BuildOfferSnapshots.lean'
    path.write_text('\n\n'.join(chunks)+'\n')
    return path


def main(setup_file):
    setup = json.loads(setup_file.read_text())
    module = Path(setup['importArts']['ElfTheory.CacheBuild'][0][0]).resolve()
    source = module.with_suffix('.lean')
    if not source.exists():
        source = (module.parents[5] / 'ElfTheory/CacheBuild.lean')
    trace = json.loads((ROOT / 'theory/.lake/build/lib/lean/ReplacementCmd.trace').read_text())
    lean = next(arg for arg in shlex.split(trace['log'][0]['message'][3:]) if arg.endswith('/bin/lean'))
    with TemporaryDirectory(prefix='elf-offer-migration-') as temp:
        work = Path(temp)
        snapshot = snapshots(work, source.read_text())
        for src in (snapshot, HERE/'AttachedBuildOffer.lean', HERE/'BuildOfferMigration.lean'):
            setup['name'] = src.stem
            cfg = work / 'check.setup.json'
            cfg.write_text(json.dumps(setup))
            obj = work / src.with_suffix('.olean').name
            sp.run([lean, '-DwarningAsError=true', '--setup', cfg, '-o', obj, src], check=True, cwd=work)
            setup['importArts'][src.stem] = [[str(obj)]]
            print(f'{src.name}: {len(src.read_bytes().splitlines())} lines, {src.stat().st_size} bytes', flush=True)


if __name__ == '__main__':
    main(Path(sys.argv[1]))
