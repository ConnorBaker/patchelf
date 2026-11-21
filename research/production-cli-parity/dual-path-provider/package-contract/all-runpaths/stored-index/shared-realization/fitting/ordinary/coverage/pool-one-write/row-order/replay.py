"""Check the observer and two representative orders against the original Lean consumers."""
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
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
pin = 'b1fdcd3026753cf6f79779607988bca012a5817a'
ledger = json.loads(gzip.decompress((here / 'lower.json.gz').read_bytes()))
tables = runpy.run_path(str(here.parent / 'check.py'))['tables']
digest = lambda data: hashlib.sha256(data).hexdigest()

def active(src):
    dyn = tables(src)[-1]
    slots = list(struct.iter_unpack('<QQ', src[dyn[4]:dyn[4]+dyn[5]]))
    return slots[:next(i for i,r in enumerate(slots) if r[0] == 0)]

def write_rows(src, rows):
    dyn = tables(src)[-1]
    assert 16 * (len(rows)+1) <= dyn[5]
    out = bytearray(src)
    for i, row in enumerate(rows + [(0, 0)]):
        struct.pack_into('<QQ', out, dyn[4]+16*i, *row)
    return bytes(out)

def insert_at(first, cut):
    rows = active(first)
    path, = [r for r in rows if r[0] in (15,29)]
    # Permute only the active words. Even the first NULL's residual value is retained.
    dyn = tables(first)[-1]
    offset = dyn[4]
    end = offset + 16*len(rows)
    keep = [r for r in rows if r[0] not in (15,29)]
    permuted = keep[:cut] + [path] + keep[cut:]
    return first[:offset] + b''.join(struct.pack('<QQ', *r) for r in permuted) + first[end:]

def object_at(src, row, delta):
    sections = tables(src)[4]
    dx, = [i for i,r in enumerate(sections) if r[1] == 6]
    sym, = [r for r in sections if r[1] == 2]
    offset = next(p for p in range(sym[4], sym[4]+sym[5], 24) if src[p+4] == 4)
    out = bytearray(src)
    struct.pack_into('<BBHQQ', out, offset+4, 1, 0, dx, sections[dx][3]+16*row+delta, 1)
    return bytes(out)

def trace(src):
    rows = active(src)
    return {'sha256': digest(src), 'paths': [i for i,r in enumerate(rows) if r[0] in (15,29)],
            'needed': [r[1] for r in rows if r[0] == 1],
            'lazy_needed': [b[1] for a,b in zip(rows,rows[1:]) if a == (0x6ffffdfd,1) and b[0] == 1]}

def run(sdk, lower, fixture, work):
    env = os.environ | {'PATH': str(sdk)+os.pathsep+os.environ['PATH'],
                        'LEAN_PATH': str(work)}
    def command(*args):
        result = subprocess.run(args, env=env, cwd=work, text=True, capture_output=True)
        if result.returncode:
            raise RuntimeError(f'{args} failed ({result.returncode})\n{result.stdout}{result.stderr}')
        return result.stdout
    def original(rel):
        return subprocess.check_output(['git','-C',repo,'show',pin+':lean/'+str(rel)])
    def compile_file(rel):
        log = command(sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel)
        assert 'sorryAx' not in log and 'warning:' not in log, log
        return log
    assert 'version 4.29.1' in command(sdk/'lean','--version')
    visited = set()
    def bind(mod):
        if mod in visited:
            return
        row = ledger[mod]
        for dep in row['direct']:
            bind(dep)
        rel = Path(*mod.split('.')).with_suffix('.lean')
        src = original(rel)
        assert digest(src) == row['sourceSHA']
        (work/rel).parent.mkdir(parents=True,exist_ok=True)
        (work/rel).write_bytes(src)
        if lower:
            for ext, expected in row['facets'].items():
                facet = rel.with_suffix(ext)
                assert digest((lower/facet).read_bytes()) == expected
                (work/facet).symlink_to(lower/facet)
        else:
            compile_file(rel)
        resolved = [Path(p) for p in command(sdk/'lean','--deps',rel).splitlines()]
        expected = {work/Path(*dep.split('.')).with_suffix('.olean') for dep in row['direct']}
        assert {p for p in resolved if 'Patchelf' in p.parts} == expected
        visited.add(mod)
    bind('Patchelf.Elf.MappedPathSet')
    assert set(ledger) == visited
    rel = Path('Patchelf/Elf/PathRoleRequest.lean')
    (work/rel).parent.mkdir(parents=True,exist_ok=True)
    (work/rel).write_bytes(original(rel))
    compile_file(rel)
    proofs = {}
    for name in ('Position','CheckPosition'):
        filename = Path(name+'.lean')
        shutil.copyfile(here/filename, work/filename)
        proofs[name] = compile_file(filename).splitlines()
        command(sdk/'leanchecker',name)
    return {'source':pin, 'compiler':'4.29.1', 'axioms':proofs['Position'],
            'cases':controls(command,sdk,fixture,work)}

def controls(command,sdk,fixture,work):
    src = fixture.read_bytes()
    assert digest(src) == 'c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7'
    rows = active(src)
    assert [r[0] for r in rows[:5]] == [1,1,14,15,12]
    cases = {'installed':src, 'old_path_tag':object_at(src,3,0), 'old_strtab_byte':object_at(src,12,10),
             'separated_duplicates':write_rows(src, rows[:1]+[rows[3]]+rows[1:]),
             'positional_extension':write_rows(src, [(0x6ffffdfd,1),rows[3]]+rows[:3]+rows[4:])}
    report = {}
    for name,data in cases.items():
        source, out = work/'source', work/'out'
        source.write_bytes(data)
        command(sdk/'lean','--run','CheckPosition.lean','move',source,out)
        first = out.read_bytes()
        trailing = insert_at(first, len(active(first))-1)
        caseset = {'source':trace(data)}
        for label, candidate in [('first',first),('trailing',trailing)]:
            out.write_bytes(candidate)
            verdict = command(sdk/'lean','--run','CheckPosition.lean','check',source,out).splitlines()
            rejected = (name,label) in [('old_path_tag','trailing'),('old_strtab_byte','first')]
            assert verdict == ['requested=true policies=true',
                               'objects='+str(not rejected).lower()+' relocations=true versions=true',
                               'check refused: initial object data changed' if rejected else 'check=true'], verdict
            caseset[label] = trace(candidate) | {'actual_check':verdict}
            assert caseset[label]['needed'] == caseset['source']['needed']
        if name in ('old_path_tag','old_strtab_byte'):
            offset = tables(data)[-1][4] + (3*16 if name == 'old_path_tag' else 12*16+10)
            caseset['object_offset'] = offset
            caseset['source_first_trailing_bytes'] = [b[offset] for b in (data,first,trailing)]
            cuts = list(range(len(active(first))))
            files = [work / f'cut-{i}' for i in cuts]
            bytes_seen = []
            for cut, filename in zip(cuts, files):
                candidate = insert_at(first,cut)
                filename.write_bytes(candidate)
                bytes_seen.append(candidate[offset])
            accepted = command(sdk/'lean','--run','CheckPosition.lean','cuts',source,*files).splitlines()
            assert len(accepted) == len(cuts) and all(v in ('true','false') for v in accepted)
            caseset['cuts_with_original_object_byte'] = [i for i,b in enumerate(bytes_seen) if b == data[offset]]
            caseset['cuts_passing_full_check'] = [i for i,v in enumerate(accepted) if v == 'true']
            expected = [3] if name == 'old_path_tag' else list(range(12,31))
            assert caseset['cuts_with_original_object_byte'] == caseset['cuts_passing_full_check'] == expected
        report[name] = caseset
    assert report['positional_extension']['first']['lazy_needed'] == []
    assert report['positional_extension']['trailing']['lazy_needed'] == [rows[0][1]]
    return report

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path)
    parser.add_argument('--lower',type=Path, help='replay with the recorded exact 40-module lower facets')
    parser.add_argument('--libz',type=Path,default=Path.home()/'.mamba/envs/handheld/lib/libz.so.1.3.2')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as td:
        print(json.dumps(run(args.sdk.resolve(), args.lower.resolve() if args.lower else None,
                             args.libz, Path(td)), indent=2))
