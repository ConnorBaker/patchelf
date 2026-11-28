"""Check the fixed-index reverse on the official full-map AArch64 provider and its two static observers."""
import ctypes
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
fixture = runpy.run_path(str(here / 'official-compact.py'))


def observed(file, va):
    provider = ctypes.CDLL(str(file))
    lm = ctypes.c_void_p()
    assert ctypes.CDLL(None).dlinfo(ctypes.c_void_p(provider._handle), 2, ctypes.byref(lm)) == 0
    return ctypes.c_uint8.from_address(ctypes.c_size_t.from_address(lm.value).value + va).value


def check(w, source, rules, requester, broader):
    root = here.parents[3]
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [w, root/'theory/.lake/build/lib/lean',
        root/'editor/.lake/build/lib/lean', root/'editor/proofs/.lake/packages/batteries/.lake/build/lib/lean']))
    interval = root/'research/production-resolution-cache/IntervalAssignments.lean'
    for unit in [interval, here/'SpellingBatch.lean', here/'PrefixWriter.lean', here/'PrefixSource.lean']:
        shutil.copy2(unit,w)
        subprocess.run(['lean','-DwarningAsError=true','-o',unit.stem+'.olean',unit.name],
                       cwd=w, env=env, check=True)
    src = source.read_bytes()
    refs, pool, pos = fixture['roles'](src)
    _, _, sections = fixture['sections'](src)
    h, = (s for s in sections if s[1] == 0x6ffffff6)
    dynstr, = (s for s in sections if s[1] == 3 and s[4] == pos)
    static, = (s for s in sections if s[1] == 2)
    names = sections[static[6]]
    sym, = (p for p in range(static[4], static[4]+static[5], static[9])
            if src.startswith(b'completed.0\0', names[4]+struct.unpack_from('<I', src, p)[0]))
    assert (src[sym+4], struct.unpack_from('<Q', src, sym+16)[0]) == (1, 1)
    reverse = dict(line.split()[::-1] for line in rules.read_bytes().splitlines())
    (w/'rmap').write_bytes(b''.join(k+b' '+v+b'\n' for k,v in reverse.items()))
    required = set()
    for p,(role,width) in refs.items():
        i = int.from_bytes(src[p:p+width], 'little')
        n = pool[i:pool.index(0,i)]
        if role == 'symbol' and n in reverse:
            required.add(pos+i+len(reverse[n]))
    for delta in [None, 2, 3]:
        case = w/str(delta)
        case.mkdir()
        new = case/'libmany-syms.so'
        image = case/'input.so'
        raw = bytearray(src)
        if delta is not None:
            va = dynstr[3]+pool.index(b'f1_special_suffix\0')+delta
            struct.pack_into('<HQ', raw, sym+6, sections.index(dynstr), va)
        image.write_bytes(raw)
        p = subprocess.run(['lean','-DwarningAsError=true','--run',here/'ReversePrefixes.lean',image,rules,new], capture_output=True, env=env)
        assert (p.returncode == 0) == (delta != 2)
        if delta == 2:
            assert b'source changes observed storage' in p.stderr and not new.exists()
        if new.exists():
            data = new.read_bytes()
            assert len(data) == len(raw)
            diff = {i for i,(a,b) in enumerate(zip(raw,data)) if a != b}
            assert diff - set(range(h[4],h[4]+h[5])) == required and all(data[i] == 0 for i in required)
            assert len(required) == 2004
            subprocess.run([requester], env=dict(os.environ,LD_BIND_NOW='1',LD_LIBRARY_PATH=str(case)), check=True)
        if delta is None:
            subprocess.run([broader,'--set-rpath','changed_rpath',new], check=True)
            assert subprocess.check_output([broader,'--print-rpath',new]) == b'changed_rpath\n'
            subprocess.run([requester], env=dict(os.environ,LD_BIND_NOW='1',LD_LIBRARY_PATH=str(case)), check=True)
        else:
            alternative = case/'broader.so'
            subprocess.run([broader,'--rename-dynamic-symbols',w/'rmap','--output',alternative,image], check=True)
            before = observed(image,va)
            assert before == (95 if delta == 2 else 115) and observed(alternative,va) == before
            assert delta == 2 or observed(new,va) == before
            print(f'original OBJECT at {va} retained {before}, fixed-index admitted={new.exists()}')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d:
        check(Path(d), *(Path(arg).resolve() for arg in sys.argv[1:]))
