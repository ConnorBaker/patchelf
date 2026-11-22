"""Materialize the stored wire law on a matching typed caller and check both original schedules."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = Path(sp.check_output(['git', '-C', HERE, 'rev-parse', '--show-toplevel'], text=True).strip())
ANCESTOR = 'research/production-cli-parity/dual-path-provider/package-contract/all-runpaths'
WIRE = ANCESTOR + '/wire-validity'
STORED = ANCESTOR + '/stored-index/wire-validity'
TYPED = 'research/lean-api-audits/ordered-edit-observation/retag/empty-support'
PIN = 'd08532d7e5b4d162c9b1e9e42e2224fe4629db83'
ORDER = 'Core ShapeUpdate NativeHeaderFrame SectionFrame RowsCongruent DecodedFrame FiniteTyped WireValidation Local MultiValid SectionRights StoredWire'.split()

def blob(path):
    return sp.check_output(['git', '-C', REPO, 'show', PIN + ':' + path])

def materialize(work):
    for area, names in [(WIRE, ['Local', 'MultiValid', 'SectionRights']), (TYPED, ['FiniteTyped', 'WireValidation'])]:
        for n in names:
            (work/(n+'.lean')).write_bytes(blob(f'{area}/{n}.lean'))
    prep = work/'prepare.py'
    prep.write_bytes(blob(WIRE+'/prepare.py'))
    sp.run([sys.executable, prep, REPO], cwd=work, check=True)
    for patch in [blob(STORED+'/typed.patch'), (HERE/'current-validator.patch').read_bytes()]:
        sp.run(['patch', '-s', '-p1'], cwd=work, input=patch, check=True)
    local = work/'Local.lean'
    local.write_text(local.read_text().removeprefix('import Package\n'))
    finite = work/'FiniteTyped.lean'
    finite.write_text(finite.read_text().split('theorem validate_iff',1)[0]+'end Patchelf.Research.ProductionInsertion\n')
    source = blob(STORED+'/Certified.lean').decode().split('end PackageRpath.Wire',1)[0]
    (work/'StoredWire.lean').write_text(source.replace('import Bound\n','').replace(' StoredRunpath RetagPackage','')+'end PackageRpath.Wire\n')
    shutil.copyfile(HERE/'WireCase.lean', work/'WireCase.lean')

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inspect(sdk, bases, run):
    rows = {}
    def collect(n):
        if n in rows: return
        rel = Path(*n.split('.'))
        src = next(p/rel.with_suffix('.lean') for p in bases if (p/rel.with_suffix('.olean')).is_file())
        if n in ('Cli.Basic', 'Cli.Extensions'):
            anchor = next(p for p in HERE.parents if p.name == 'bootstrap')
            previous = json.loads(gzip.decompress((anchor/'bindings.json.gz').read_bytes()))['modules'][n]
            facets = {s:sha(src.with_suffix(s)) for s in previous['facets']}
            fitted = next(p for p in HERE.parents if p.name == "fitted-bits")
            bound = json.loads(gzip.decompress((fitted/"ordinary-source/parent-vm.json.gz").read_bytes()))
            assert facets == bound["facets"][n]
            rows[n] = dict(lines=previous['physical'], source=previous['source'], imports=previous['direct'], facets=facets)
            for d in rows[n]['imports']: collect(d)
            return
        deps = []
        for line in run([sdk/'lean','--deps',src]).splitlines():
            out = Path(line)
            for base in bases:
                if out.is_relative_to(base):
                    deps.append('.'.join(out.relative_to(base).with_suffix('').parts))
                    break
        rows[n] = {'lines': len(src.read_bytes().splitlines()), 'source': sha(src), 'imports': sorted(set(deps)),
                   'facets': {s:sha(f) for s in ['.olean','.olean.private','.olean.server','.ir']
                              if (f:=src.with_suffix(s)).is_file()}}
        for d in deps: collect(d)
    for n in ['StoredWire','WireCase']: collect(n)
    return rows

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('sdk', type=Path, help='Lean 4.29.1 bin directory')
    ap.add_argument('original', type=Path, help='original-dispatch/package.py main.so')
    ap.add_argument('tiers', nargs='+', type=Path, help='bound typed caller tier(s), in normal import order')
    a = ap.parse_args()
    sdk, original = a.sdk.resolve(), a.original.resolve()
    assert sha(original) == '59970b29a50c9ec71263f52982192389855b3e58edaf4c67ed98873d584f19ea'
    with tempfile.TemporaryDirectory(prefix='stored-wire-') as tmp:
        work = Path(tmp)
        bases = [work] + [t.resolve() for t in a.tiers]
        env = os.environ | {'LEAN_PATH':os.pathsep.join(map(str,bases)), 'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
        def run(cmd):
            return sp.check_output(cmd, cwd=work, env=env, text=True)
        materialize(work)
        for n in ORDER+['WireCase']:
            run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
        actual = inspect(sdk,bases,run)
        expected = json.loads(gzip.decompress((HERE/'bindings.json.gz').read_bytes()))
        assert expected == actual, [n for n in actual.keys()|expected.keys() if actual.get(n)!=expected.get(n)]
        run([sdk/'leanchecker','--fresh','StoredWire'])
        log = run([sdk/'lean','--run','WireCase.lean',original])
        assert log == (HERE/'controls.log').read_text()
        print(log,end='')

if __name__=='__main__':
    main()
