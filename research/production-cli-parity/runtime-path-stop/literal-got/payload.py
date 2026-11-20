"""Elect a different location for the same file and mapped opaque payload."""
import argparse
import json
from pathlib import Path
import struct
import subprocess

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ["sources","work","lean"]:
    parser.add_argument("--"+key, required=True, type=Path)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir()
subprocess.run(["cc","-Wall","-Wextra","-Werror",here/"payload.c","-ldl","-o",work/"payload"],check=True)

def observe(client, path):
    return list(map(int,subprocess.check_output([client,path],text=True).split()))

result = {}
for src in sorted(args.sources.resolve().glob("*.guarded.so")):
    raw = src.read_bytes()
    out = bytearray(raw)
    ph = struct.unpack_from("<Q",raw,32)[0]
    stride, count = struct.unpack_from("<HH",raw,54)
    rows = [(p,struct.unpack_from("<II6Q",raw,p)) for p in range(ph,ph+stride*count,stride)]
    [dyn] = [row for _,row in rows if row[0]==2]
    [(watch,program)] = [(p,row) for p,row in rows if row[0]==0x60000042]
    assert program[2:5]==dyn[2:5] and program[5:8]==(1,1,1)
    start,end = dyn[2],dyn[2]+dyn[5]
    stop = next(p for p in range(start,end,16) if struct.unpack_from("<Q",raw,p)[0]==0)
    assert struct.unpack_from("<Q",raw,start)[0]==29
    out[start:stop] = raw[start+16:stop+16]
    # The newly filtered table ends one row earlier. The original NULL row
    # is now outside the active table but inside the original mapped LOAD.
    elected = stop
    out[elected] = raw[start]
    address = dyn[3]+elected-start
    struct.pack_into("<QQQ",out,watch+8,elected,address,address)
    dest = work/src.name
    dest.write_bytes(out)
    before = observe(work/"payload",src)
    after = observe(work/"payload",dest)
    expected = observe(args.sources/"observer",src)
    actual = observe(args.sources/"observer",dest)
    assert before==[dyn[3],29,29] and after==[address,29,4]
    assert actual==[*expected[:3],0] and out[elected]==raw[program[2]] and out[start]!=raw[start]
    subprocess.run([args.lean,"--run",here/"Payload.lean",src,dest],check=True)
    result[src.name]=dict(originalOpaque=before,freshOpaque=after,ordinaryObservers=actual,
                          size=len(out),changedBytes=sum(x!=y for x,y in zip(out,raw)),
                          originalFileOffset=start,selectedFileOffset=elected)
assert len(result)==4
print(json.dumps(result,indent=2))
