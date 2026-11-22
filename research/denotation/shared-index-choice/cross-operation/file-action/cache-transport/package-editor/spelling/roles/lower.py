"""Assemble just the existing source components used to prove a fresh role election."""
from pathlib import Path
import gzip
import hashlib
import json
import runpy
import sys

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if p.name == 'research').parent
SCHEDULE = REPO / (
    'research/denotation/page-tail/soname/mixed/ordered-cuts/declared-storage/operation-retention/'
    'typed-add/defined-pool/combined-publication/terminal-load/bootstrap/alternative-winner/'
    'fitted-bits/nix-reference/package-observer/source-schedule/role-election')
READ = REPO / (
    'research/production-cli-parity/add-rpath-composition/role-transfer/common-index/public/'
    'fresh-roles/Read.lean')
DONOR = runpy.run_path(str(SCHEDULE.parent/'fresh-meaning/replay.py'))
DB = json.load(gzip.open(SCHEDULE/'bindings.json.gz'))['modules']


def materialize(stage):
    stage.mkdir(parents=True, exist_ok=True)
    roots = ['Paired', 'GroupPair', 'Elections', 'CountsForRows']
    done = set()
    for name in roots:
        assert name in DB
    def install(name):
        if name in done or name.startswith(('Patchelf.', 'Cli.')):
            return
        meta = DB[name]
        deps = ['NoteMemoryView'] if name == 'Read' else meta['direct']
        for dep in deps:
            install(dep)
        saved = next((p for p in [SCHEDULE/(name+'.lean'), SCHEDULE.parent/'linked-occurrence/actual-sections'/(name+'.lean'),
                                  SCHEDULE.parent/'fresh-meaning/counts'/(name+'.lean')] if p.exists()),None)
        data = saved.read_bytes() if saved else DONOR['source'](name)
        if hashlib.sha256(data).hexdigest() != meta['source']:
            data = DONOR['source'](name)
        assert hashlib.sha256(data).hexdigest() == meta['source'], name
        if name == 'RowPair':
            text = data.decode()
            data = ('import ScalarRole\nopen Patchelf Elf ClassView StoredNeeded\nnamespace StoredSections\n' +
                    text[text.index('abbrev demand'):text.index('abbrev requested')] +
                    text[text.index('def values'):text.index('structure RowPair')] + 'end StoredSections\n').encode()
        if name == 'Elections':
            data = b'import PhysicalOwners\n' + data
        if name == 'Read':
            data = READ.read_bytes()
            assert hashlib.sha256(data).hexdigest() == 'a2ede482b1940325713322ade3b1d00b5c2e98c9a4f2ecf49c169553bcdd1744'
        src = stage/(name + '.lean')
        if src.exists() and src.read_bytes() != data:
            raise ValueError(f'conflicting source {name}')
        if not src.exists():
            src.write_bytes(data)
        done.add(name)
    for name in roots:
        install(name)
    for name in ("SpellingRows", "SpellingMapped", "SpellingSections", "SpellingRoleEffect"):
        (stage / (name + ".lean")).write_bytes((HERE / (name + ".lean")).read_bytes())


if __name__ == '__main__':
    materialize(Path(sys.argv[1]).resolve())
