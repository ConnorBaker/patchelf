"""Enumerate version-halfword preservation for one measured ELF64 package layout."""
import hashlib
import json
from pathlib import Path
import runpy
import struct
import sys


def starts(src):
    here = Path(__file__).resolve().parent
    read = runpy.run_path(str(here.parents[1]/'check-soname-suffix.py'))['dynamic']
    b = src.read_bytes()
    assert hashlib.sha256(b).hexdigest() == json.loads((here/'results.json').read_text())['slack']['source']
    row, _, pool = read(b)
    version = row(0x6ffffff0)[1]
    start = row(5)[1]
    assert start == pool and row(9)[1] == 24 and row(20)[1] == 7
    phoff, = struct.unpack_from('<Q', b, 32)
    width, count = struct.unpack_from('<HH', b, 54)
    loads = [struct.unpack_from('<IIQQQQQQ', b, phoff+width*i) for i in range(count)]
    first, second = [h for h in loads if h[0]==1]
    assert first[2]==first[3]==0 and first[5]==first[6]==version
    uses=[]
    for ptr, size in [(7,8), (23,2)]:
        va, length=row(ptr)[1],row(size)[1]
        assert va+length<=first[5] and length % 24==0
        for _, info, _ in struct.iter_unpack('<QQq',b[va:va+length]):
            i, kind=divmod(info,2**32)
            if i and kind not in (0,256,1027,1032):
                uses.append(i)
    cells=sorted(set(uses))
    payload=b[pool:pool+row(10)[1]]+b'$ORIGIN/../lib\0'
    limit=2*(max(cells)+1)
    assert version+limit+len(payload)<=second[2]
    assert b[version:version+limit+len(payload)]==bytes(limit+len(payload))
    # For these starts the earlier cleanup in the copied pool writes past
    # every VERSYM halfword. The original pool's scrub lies below VERSYM.
    index=row(15)[1]
    assert index>=limit and pool+index+len(b'$ORIGIN/')<=version
    out=[]
    for k in range(limit+1):
        def differs(i):
            return any(0<=p-k<len(payload) and payload[p-k]!=0 for p in [2*i,2*i+1])
        out.append([i for i in cells if differs(i)])
    return {'source_sha256':hashlib.sha256(b).hexdigest(), 'uses':len(uses), 'distinct_ordinals':len(cells),
            'largest_ordinal':cells[-1], 'occurrences_of_largest':uses.count(cells[-1]), 'versym_address':version,
            'tested_displacements_inclusive':[0,limit], 'preserving':[k for k,changed in enumerate(out) if not changed],
            'boundary_damage':{str(k):out[k] for k in range(limit-2,limit+1)},
            'minimum_distinct_ordinals_changed_at_rejected_start':min(len(v) for v in out if v)}


if __name__=='__main__':
    source = Path(sys.argv[1])
    result = starts(source)
    if len(sys.argv)==3:
        # The first byte beyond the shortest fitting payload is occupied.
        data = bytearray(source.read_bytes())
        read = runpy.run_path(str(Path(__file__).resolve().parents[2]/'check-soname-suffix.py'))['dynamic']
        row, _, _ = read(data)
        obstacle = result['versym_address'] + min(result['preserving']) + row(10)[1] + len(b'$ORIGIN/../lib\0')
        assert data[obstacle] == 0
        data[obstacle] = 165
        with Path(sys.argv[2]).open('xb') as new:
            new.write(data)
    print(json.dumps(result,indent=2))
