"""Compare the current-file interpreter with upstream removal and a narrower writer."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ('inputs','outputs','imports','mathlib','lake','oracle','out'):
    parser.add_argument('--'+key, type=lambda s: Path(s).resolve(), required=True)
a = parser.parse_args()
a.out.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent
group = here.parent.parent
env = {k: os.environ[k] for k in ('PATH','HOME') if k in os.environ}
env['LEAN_PATH'] = str(a.imports)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def run(cmd, success=True):
    r = subprocess.run(cmd, cwd=a.mathlib, env=env, capture_output=True, text=True, timeout=120)
    assert (r.returncode == 0) == success and 'warning:' not in r.stdout+r.stderr, r
    return (r.stdout if success else r.stderr).strip()
def lean(main,*args,success=True):
    return run([a.lake,'env','lean','--run',main,*args],success)
def oracle(src,out):
    run([a.oracle,'--remove-rpath','--output',out,src])
def tables(b):
    assert b[:6] == b'\x7fELF\x02\x01'
    phoff,shoff=struct.unpack_from('<2Q',b,32)
    phnum=struct.unpack_from('<H',b,56)[0]
    shnum=struct.unpack_from('<H',b,60)[0]
    ph=[struct.unpack_from('<II6Q',b,phoff+i*56) for i in range(phnum)]
    sh=[struct.unpack_from('<IIQQQQIIQQ',b,shoff+i*64) for i in range(shnum)]
    d,=[p for p in ph if p[0]==2]
    rows=[struct.unpack_from('<2Q',b,o) for o in range(d[2],d[2]+d[5],16)]
    n=next(i for i,r in enumerate(rows) if not r[0])
    return shoff,sh,d,rows,n
def geometry(b):
    _,_,d,rows,n=tables(b)
    return [len(b),d[2],d[3],d[5],d[6],n,rows[n][1]]
report={'upstream_sha256':sha(a.oracle.read_bytes()),'cases':[],'controls':{}}
ctl=json.loads((here.parent/'controls.json').read_text())['cases']
reader=here/'Review.lean'
writer=here.parent/'sources/IndependentRemovalMain.lean'
raw_writer=group/'runtime-removal/sources/RemovePathMain.lean'
for i,c in enumerate(ctl):
    s=a.inputs/f'case-{i}.elf'
    dst=a.outputs/f'removed-{i}.elf'
    off=a.out/f'upstream-{i}.elf'
    before=s.read_bytes()
    assert sha(before)==c['source'] and sha(dst.read_bytes())==c['output']
    oracle(s,off)
    assert s.read_bytes()==before
    obs=lean(reader,'triple',s,dst,off)
    values=[p.read_bytes() for p in (s,dst,off)]
    path=bytes(c['path'][0][1])+b'\0'
    record=dict(source=c['source'],candidate=c['output'],upstream=sha(values[2]),actual_observers=obs.splitlines(),
                byte_equal=values[1]==values[2],geometry=[geometry(x) for x in values],
                raw_path_counts=[x.count(path) for x in values])
    assert record['byte_equal']==(i>=2)
    assert len(set(record['raw_path_counts']))==1
    report['cases'].append(record)
for control,delta in [('destructive',0),('residual',-4),('two-path-tags',None)]:
    source=(a.inputs/'case-0.elf').read_bytes()
    b=bytearray(source)
    st,sh,d,rows,n=tables(b)
    off=d[2]+16*(n-1)
    assert rows[n-1][0]==29
    if delta is None:
        assert rows[n+1]==(0,0)
        struct.pack_into('<2Q',b,off+16,15,rows[n-1][1])
    else:
        va=d[3]+off-d[2]+delta
        tag=next(i for i,r in enumerate(rows[:n]) if r[0]==6)
        idx=next(i for i,s in enumerate(sh) if s[1]==11)
        struct.pack_into('<Q',b,d[2]+16*tag+8,va)
        struct.pack_into('<3Q',b,st+idx*64+16,va,off+delta,24)
    src=a.out/f'{control}.elf'
    src.write_bytes(b)
    dest=a.out/f'{control}-destination'
    dest.write_bytes(b'preserve')
    policies=lean(reader,'policies',src)
    refused=lean(writer,src,dest,success=False)
    assert dest.read_bytes()==b'preserve'
    actual=a.out/f'{control}-alternative'
    if delta is None:
        oracle(src,actual)
    else:
        lean(raw_writer,src,actual)
    assert src.read_bytes()==b
    out=lean(reader,'triple',src,actual,actual,success=delta!=0)
    names=None
    if delta is not None:
        def names_of(file):
            text=lean(group/'runtime-symbol-runpath-choice/SymbolRunpathMain.lean','read',file)
            return ast.literal_eval(text.replace('true','True').replace('false','False'))[2]
        names=[names_of(file) for file in (src,actual)]
        expected=[(True,list(b'lize'))] if delta==0 else [(False,[])]
        assert names==[expected,[(False,[])]]
    if delta==0: assert 'removal effect differs' in out
    if delta is not None: assert 'trailing tag overlaps selected symbol resources' in policies
    if delta==-4: assert 'names=1' in out
    if delta is None: assert 'paths=2→0' in out
    report['controls'][control]=dict(source=sha(b),policies=policies.splitlines(),public_refusal=refused,
                    destination_preserved=True,selected_names=names,alternative_output=sha(actual.read_bytes()),actual_observer=out)
(a.out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
