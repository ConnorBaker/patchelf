"""Observe GNU provider and auxiliary names against each file's runtime DT_STRSZ."""
import json
import struct
import sys
from pathlib import Path

def observe(path):
    data = path.read_bytes()
    def fields(fmt, offset):
        return struct.unpack_from('<' + fmt, data, offset)
    start, = fields('Q', 32)
    stride, count = fields('HH', 54)
    programs = [fields('IIQQQQQQ', start + i * stride) for i in range(count)]
    def backing(addr):
        candidates = {off + addr - va for typ, _, off, va, _, size, _, _ in programs
                      if typ == 1 and va <= addr < va + size}
        assert len(candidates) == 1
        return candidates.pop()
    _, _, dyn, _, _, size, _, _ = next(p for p in programs if p[0] == 2)
    tags = {}
    for pos in range(dyn, dyn + size, 16):
        tag, value = fields('QQ', pos)
        if not tag:
            break
        tags[tag] = value
    pool = backing(tags[5])
    length = tags[10]
    def name(index):
        end = data.index(b'\0', pool + index)
        return dict(index=index,text=data[pool + index:end].decode(),within=end < pool + length)
    pos = backing(tags[0x6ffffffe])
    groups = []
    while True:
        revision, count, code, aux, step = fields('HHIII', pos)
        group = dict(provider=name(code),revision=revision,aux=[])
        a = pos + aux
        for _ in range(count):
            h, flags, other, index, jump = fields('IHHII', a)
            group['aux'].append(dict(hash=h,flags=flags,other=other,name=name(index)))
            a += jump
        groups.append(group)
        if not step:
            break
        pos += step
    return dict(strsz=length,groups=groups)
print(json.dumps([observe(Path(arg)) for arg in sys.argv[1:]], indent=2))
