"""Inspect actual ELF32 PT_LOAD permissions and glibc's page-rounded PT_GNU_RELRO."""
from pathlib import Path
from struct import unpack_from
import hashlib

def observe(file):
    data = Path(file).read_bytes()
    phoff = unpack_from('<I', data, 28)[0]
    phsize, phnum = unpack_from('<HH', data, 42)
    headers = [unpack_from('<8I', data, phoff + phsize*i) for i in range(phnum)]
    loads = [p for p in headers if p[0] == 1]
    relro, = (p for p in headers if p[0] == 0x6474e552)
    start, end = relro[2]//4096, (relro[2]+relro[5])//4096
    init = {}
    for p in loads:
        if p[5]:
            for page in range(p[2]//4096, (p[2]+p[5]+4095)//4096):
                init[page] = p[6]
    after = dict(init)
    for page in range(start, end):
        assert page in after
        after[page] = 4
    dynamic, = (p for p in headers if p[0] == 2)
    slots = []
    for offset in range(0, dynamic[4], 8):
        tag, _ = unpack_from('<II', data, dynamic[1]+offset)
        if tag == 0:
            break
        if tag == 21:
            va = dynamic[2]+offset+4
            owners = [p for p in loads if p[2] <= va and va+4 <= p[2]+p[4]]
            backing = owners[-1][1]+va-owners[-1][2]
            assert backing == dynamic[1]+offset+4
            slots.append((hex(va),hex(backing),init[va//4096],after[va//4096]))
    assert len(slots)==1
    valid = all(p[4]<=p[5] and p[1]+p[4]<=len(data) and p[2]+p[5]<=2**32 for p in loads)
    print(Path(file).name, 'RELRO',hex(start*4096),hex(end*4096),'DEBUG',*slots[0],
          'LOAD_bounds',valid,'permissions',hashlib.sha256(repr(sorted(after.items())).encode()).hexdigest()[:16])
    return init,after

for names in [('ordinary','ordinary.compact','ordinary.placed'),('large','large.compact','large.placed'),
              *((n,n+'.normal',n+'.sparse') for n in ['below','equal','above','unaltered'])]:
    src,*dst = [observe(Path('data',n)) for n in names]
    assert all(x==src for x in dst)
