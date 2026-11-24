"""Measure actual eager binding and GNU lookup work on an upstream-built local package."""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
TESTS = HERE.parents[3] / 'editor/tests'
sys.path[:0] = [str(TESTS), str(HERE.parent)]
from comparison import sections
from rename import symbol_names
from replay import hash32


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def execute(*args, env=None):
    p = subprocess.run(args, capture_output=True, text=True, env=env or {'LC_ALL':'C','PATH':'/usr/bin:/bin'})
    return {'status':p.returncode, 'stdout':p.stdout, 'stderr':p.stderr}


def lookup(file, name, probe):
    raw = file.read_bytes()
    index = symbol_names(file, sections).index(name)
    gh = next(row for row in sections(raw)[2] if row[1] == 0x6ffffff6)
    n, first, blooms, _ = struct.unpack_from('<4I', raw, gh[4])
    start = gh[4] + 16 + 8*blooms
    h = hash32(name.encode())
    head, = struct.unpack_from('<I', raw, start + 4*(h%n))
    assert first <= head <= index
    chain = [struct.unpack_from('<I', raw, start+4*(n+i-first))[0] for i in range(head,index+1)]
    assert all(w%2 == 0 for w in chain[:-1]) and chain[-1]>>1 == h>>1
    observed = execute(probe, file, name, str(index))
    assert observed['status'] == 0 and observed['stdout'].strip() == name+' 1'
    return {'ordinal':index,'buckets':n,'chain_words':len(chain),'actual_dlsym_same_value':True}


def run(tool, program, provider, d):
    report = {'tool':digest(tool), 'official_sources':{p.name:digest(p) for p in (program,provider)}}
    probe = d/'lookup'
    subprocess.run(['cc','-Wall','-Werror',TESTS/'rename_lookup.c','-ldl','-o',probe], check=True)
    def rename(files, entries):
        m = d/'map'
        m.write_text(''.join(f'{key} {value}\n' for key, value in entries.items()))
        return execute(tool,'--rename-dynamic-symbols',m,*files)
    def launch(file, libs):
        return execute(file,env={'LC_ALL':'C','LD_LIBRARY_PATH':str(libs),'LD_BIND_NOW':'1'})
    old = d/'original'
    old.mkdir()
    pr, exe = old/provider.name, old/program.name
    shutil.copy2(program,exe)
    shutil.copy2(provider,pr)
    names = symbol_names(pr,sections)
    mapping = {f'f{i}':f'f{i}_special_suffix' for i in range(1,2001)}
    assert set(mapping) <= set(names)
    pair = {'original':launch(exe,old),'earlier':lookup(pr,'f99',probe)}
    assert pair['original']['status'] == 0
    pair['first'] = rename([pr,exe],mapping)
    if pair['first']['status'] == 0:
        assert Counter(symbol_names(pr,sections)) == Counter(mapping.get(n,n) for n in names)
        assert not set(symbol_names(exe,sections)) & mapping.keys()
        pair['lookup'] = lookup(pr,mapping['f99'],probe)
        moved = d/'relocated'
        old.rename(moved)
        pr, exe = moved/pr.name, moved/exe.name
        pair['matched'] = launch(exe,moved)
        pair['new_against_old'] = launch(exe,provider.parent)
        pair['old_against_new'] = launch(program,moved)
        assert pair['matched']['status'] == 0
        assert all(pair[key]['status'] != 0 for key in ('new_against_old','old_against_new'))
        assert '_special_suffix' in pair['new_against_old']['stderr']
        pair['reverse'] = rename([exe,pr],{v:k for k,v in mapping.items()})
        assert pair['reverse']['status'] == 0 and Counter(symbol_names(pr,sections)) == Counter(names)
        pair['restored'] = launch(exe,moved)
        assert pair['restored']['status'] == 0
    report['package'] = pair
    src = Path(subprocess.check_output(['c++','-print-file-name=libstdc++.so'],text=True).strip()).resolve()
    name = '_ZNSt11range_errorD1Ev'
    before = lookup(src,name,probe)
    same = next(f'fresh_same_bucket_{i}' for i in range(100000)
                if hash32(f'fresh_same_bucket_{i}'.encode())%before['buckets'] == hash32(name.encode())%before['buckets'])
    report['installed'] = {'source':str(src),'sha256':digest(src),'original_name':name,'before':before,'requests':{}}
    target = d/'libstdc++.so'
    for new in ('fresh_range_error_destructor',same):
        shutil.copy2(src,target)
        changed = rename([target],{name:new})
        row = {'command':changed}
        if changed['status'] == 0:
            row['after'] = lookup(target,new,probe)
            assert name not in symbol_names(target,sections)
        else:
            assert digest(target) == digest(src)
        report['installed']['requests'][new] = row
    return report


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('editor','program','provider'):
        p.add_argument(key,type=lambda x:Path(x).resolve())
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(run(args.editor,args.program,args.provider,Path(temp)),indent=2))
