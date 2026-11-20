"""Check the moved section symbols against the actual section addresses in two ELF64 files."""
import argparse
import json
from pathlib import Path
import struct

def tables(file):
    raw = file.read_bytes()
    assert raw[:6] == b"\x7fELF\x02\x01"
    start, = struct.unpack_from("<Q",raw,40)
    width, count, strings = struct.unpack_from("<HHH",raw,58)
    sections = [
        struct.unpack_from("<IIQQQQIIQQ",raw,start+i*width) for i in range(count)]
    def name(s):
        off = sections[strings][4]+s[0]
        return raw[off:raw.index(0,off)].decode()
    symbols = {}
    for i, s in enumerate(sections):
        if s[1] not in (2,11): continue
        assert s[9]==24 and s[5]%24==0
        for j in range(s[5]//24):
            key, info, other, section, val, size = struct.unpack_from("<IBBHQQ",raw,s[4]+j*24)
            if info&15 == 3:
                symbols[(i,j)] = (key,info,other,section,val,size)
    return sections,[name(s) for s in sections],symbols

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("original",type=Path)
parser.add_argument("emitted",type=Path)
args=parser.parse_args()
old,names,was=tables(args.original)
new,new_names,now=tables(args.emitted)
assert names==new_names and was.keys()==now.keys()
observations=[]
for slot, a in was.items():
    b=now[slot]
    assert a[:4]==b[:4] and a[5]==b[5]
    i=a[3]
    if i>=len(old): continue
    assert a[4]-old[i][3] == b[4]-new[i][3], (slot,a,b)
    if old[i][3]!=new[i][3]:
        observations.append({"table":names[slot[0]],"row":slot[1],"owner":names[i],
                             "before":a[4],"after":b[4]})
print(json.dumps({"allSectionSymbols":len(was),"moved":observations}))
