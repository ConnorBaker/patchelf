"""Native AArch64 experiment. Pass editor, original callable-fixture directory, empty workdir."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import struct
import subprocess
import sys

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
for arg in ("editor", "sources", "work"):
    ap.add_argument(arg, type=Path)
a = ap.parse_args()
a.work.mkdir(exist_ok=True)
assert not any(a.work.iterdir())
names = a.work / "map"
names.write_text("stub changed\n")
def u(data, pos):
    return struct.unpack_from("<Q", data, pos)[0]

def elect(data):
    ph = u(data, 32)
    count = struct.unpack_from("<H", data, 56)[0]
    hdrs = [(p, struct.unpack_from("<IIQQQQQQ", data, p))
            for p in range(ph, ph+count*56, 56)]
    [(rx, load)] = [(p, h) for p,h in hdrs if h[:2] == (1,5)]
    [(_, dyn)] = [(p, h) for p,h in hdrs if h[0] == 2]
    tags = {}
    for i in range(dyn[2], dyn[2]+dyn[5], 16):
        tag = u(data,i)
        if not tag:
            break
        assert tag not in tags
        tags[tag] = i+8
    slot = tags[0x6ffffef5]
    address = u(data,slot)
    pos = load[2]+address-load[3]
    assert load[2] <= pos and pos+36 <= load[2]+load[5]
    assert struct.unpack_from("<4I", data, pos) == (2,1,1,6)
    return rx, load, tags, pos

def lookup(path, key):
    raw = subprocess.check_output([sys.executable,here.parent/"callable/lookup.py",path,key,"changed"])
    return json.loads(raw)

def sha(data):
    return hashlib.sha256(data).hexdigest()

results = {}
for shape, export in (("whole","/long/available/original/path"), ("suffix","path")):
    for style in ("gnu","both"):
        case = shape+"-"+style
        src = a.sources / (case+"-split.so")
        input_bytes = src.read_bytes()
        assert lookup(src,export)[export] == 42
        out = a.work / (case+".so")
        subprocess.run([a.editor,"--remove-rpath","--rename-dynamic-symbols",names,"--output",out,src],check=True)
        edited = out.read_bytes()
        _,_,_,old = elect(input_bytes)
        hdr,load,tags,current = elect(edited)
        slot = tags[0x6ffffef5]
        expected = input_bytes[old:old+36]
        assert lookup(out,export) == {export:None,"changed":None}
        # On these fixed dimensions vary every combination of the three roles.
        combinations = {}
        for bits in itertools.product((0,1),repeat=3):
            hybrid = bytearray(edited)
            for restore,(lo,hi) in zip(bits,((16,24),(24,32),(32,36))):
                if restore:
                    hybrid[current+lo:current+hi] = expected[lo:hi]
            sample = a.work / (case+"-"+"".join(map(str,bits))+".so")
            sample.write_bytes(hybrid)
            combinations["".join(map(str,bits))] = lookup(sample,export)[export]
        # Keep the newly encoded linked table. Give the runtime lookup its own
        # aligned copy inside newly declared RX file/memory backing.
        assert load[5] == load[6]
        start = load[2]
        end = start+load[5]
        dest = (end+7)//8*8
        next_load = min(i for i in (struct.unpack_from("<Q",edited,p+8)[0]
            for p in range(u(edited,32),u(edited,32)+56*struct.unpack_from("<H",edited,56)[0],56)
            if struct.unpack_from("<I",edited,p)[0]==1) if i>end)
        assert dest+36 <= next_load and not any(edited[end:dest+36])
        separated = bytearray(edited)
        separated[dest:dest+36] = expected
        struct.pack_into("<QQ",separated,hdr+32,dest+36-start,dest+36-start)
        struct.pack_into("<Q",separated,slot,load[3]+dest-start)
        witness = a.work / (case+"-separated.so")
        witness.write_bytes(separated)
        assert elect(separated)[3] == dest
        assert separated[current:current+36] == edited[current:current+36]
        assert lookup(witness,export) == {export:42,"changed":None}
        assert subprocess.check_output([a.editor,"--print-rpath",witness]).strip() == b""
        symbols = subprocess.check_output(["readelf","--dyn-syms","--wide",witness],text=True)
        assert any(line.split()[-1:] == ["changed"] for line in symbols.splitlines())
        # Let glibc use the section declarations, with the rest identical.
        linked = bytearray(separated)
        sh = u(linked,40)
        step,count = struct.unpack_from("<HH",linked,58)
        rows = [struct.unpack_from("<IIQQQQIIQQ",linked,sh+i*step) for i in range(count)]
        [sym] = [r for r in rows if r[1] == 11]
        struct.pack_into("<Q",linked,tags[6],sym[3])
        struct.pack_into("<Q",linked,tags[5],rows[sym[6]][3])
        [gnu] = [r for r in rows if r[1] == 0x6ffffff6]
        struct.pack_into("<Q",linked,slot,gnu[3])
        selected = a.work / (case+"-section.so")
        selected.write_bytes(linked)
        assert lookup(selected,export) == {export:None,"changed":42}
        results[case] = dict(source=sha(input_bytes), ordinary=sha(edited), separate=sha(separated),
                             runtime_hash=dest, linked_hash=current, restored=combinations)
print(json.dumps(results,indent=2,sort_keys=True))
