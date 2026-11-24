"""Check old address readings on the frozen unshifted terminal placement."""
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from terminal_eof import ELF, PAGES, source, terminal

def loads(e):
    return [p for p in e.ps if p[0] == 1]

def owners(e, q):
    return {n:p for p in loads(e) if p[6] for n in range(p[3]//q, (p[3]+p[6]-1)//q+1)}

def reading(e, pages, q, va):
    p = pages.get(va//q)
    if p is None:
        return 'absent', None
    # In these six files, each partial BSS segment is writable. Before relocations,
    # Linux clears its trailing file page and any additional anonymous pages.
    if p[5] < p[6] and va >= p[3]+p[5]:
        assert p[1] & 2
        return 'bss', 0
    off = (p[2]//q)*q + va-(p[3]//q)*q
    if off < len(e.b):
        return 'file', e.b[off]
    if off//q == (len(e.b)-1)//q:
        return 'EOF', 0
    return 'fault', None

def summary(name):
    e = ELF(source(name))
    out = terminal(e)
    if not out:
        print(name, 'geometry refused')
        return
    z = ELF(out)
    at = len(e.b)
    a = loads(e)[0][3]+at
    outcomes = {}
    for q in PAGES:
        if any((p[2]-p[3])%q for p in loads(e)):
            continue
        orig, final = owners(e,q), owners(z,q)
        assert all(orig[n][1:4] == final[n][1:4] for n in orig)
        assert all(final[n][1] == 5 for n in final.keys()-orig.keys())
        newpages = len(final.keys()-orig.keys())
        x, y = reading(e,orig,q,a), reading(z,final,q,a)
        # Count retaining the same byte value, irrespective of physical origin.
        changes = {'file':0, 'EOF':0, 'bss':0}
        for n in orig:
            for v in range(n*q,(n+1)*q):
                before, value = reading(e,orig,q,v)
                if value is not None and value != reading(z,final,q,v)[1]:
                    changes[before] += 1
        assert x in [('EOF',0),('absent',None)] and y == ('file',47)
        assert changes['file'] > 0 and changes['bss'] == 0
        outcomes[q] = (x[0],newpages,changes['file'],changes['EOF'])
    print(name, at, len(out), outcomes)

def controls(d, lean):
    b = source('powerpc')
    e = ELF(b)
    rx, rw = loads(e)
    idx = e.ps.index(rx)
    at = len(b)
    src = {'stock':b, 'stock-out':terminal(e)}
    for length in [4096,4097]:
        s = bytearray(b)
        struct.pack_into('>II',s,e.ph+e.pe*idx+16,length,length)
        src[str(length)] = bytes(s)
        assert terminal(ELF(s)) == src['stock-out']
    for n in (0,85):
        src['extra'+str(n)] = b + bytes([n])
    for n,data in src.items():
        (d/n).write_bytes(data)
    argv = [lean,'--run',here/'PageRead.lean',str(at),*(d/n for n in src)]
    subprocess.run(argv,check=True)
    off = rw[2]+rw[5]
    for q in PAGES:
        o = owners(e,q)
        print('original alias',q,hex(off),reading(e,o,q,rx[3]+off),
              reading(e,o,q,rw[3]+rw[5]))
    for n in [4096,4097]:
        x = ELF(src[str(n)])
        o = owners(x,4096)
        print('rounded extent',n,'at EOF',reading(x,o,4096,rx[3]+at),
              'at second-page byte',reading(x,o,4096,rx[3]+4097))

if __name__ == '__main__':
    for name in 'alpha ia64 mips mipsel pie-powerpc powerpc sh4 sparc'.split():
        summary(name)
    with tempfile.TemporaryDirectory() as temp:
        controls(Path(temp), os.environ.get('LEAN','lean'))
