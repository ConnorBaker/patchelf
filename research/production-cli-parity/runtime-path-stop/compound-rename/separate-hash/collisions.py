"""Generate independently callable section and mapped hash views on native AArch64."""
import argparse
import json
import struct
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("editor",type=Path)
ap.add_argument("work",type=Path)
args = ap.parse_args()
work = args.work.resolve()
work.mkdir(exist_ok=True)
assert not any(work.iterdir())

def sections(data):
    sh = struct.unpack_from("<Q",data,40)[0]
    stride,n,index = struct.unpack_from("<HHH",data,58)
    entries = [struct.unpack_from("<IIQQQQIIQQ", data,sh+i*stride) for i in range(n)]
    names = entries[index][4]
    return {bytes(data[names+r[0]:data.index(0,names+r[0])]).decode():r for r in entries}

def tag(data, code):
    dyn = sections(data)[".dynamic"]
    for i in range(dyn[4],dyn[4]+dyn[5],16):
        t = struct.unpack_from("<Q",data,i)[0]
        if t == code:
            return i+8
        if not t:
            break
    raise ValueError(code)

def lookup(path):
    return json.loads(subprocess.check_output([sys.executable,here.parent/"callable/lookup.py",
                                               path,"path","pbSh","pauG","pati","changed"]))

def role(path, section):
    if not section:
        return lookup(path)
    data = bytearray(path.read_bytes())
    s = sections(data)
    for key,name in ((6,".dynsym"), (5,".dynstr"), (0x6ffffef5,".gnu.hash")):
        struct.pack_into("<Q",data,tag(data,key),s[name][3])
    linked = path.with_name(path.stem+"-section.so")
    linked.write_bytes(data)
    return lookup(linked)

def gnu(name):
    h = 5381
    for c in name.encode():
        h = (33*h+c) % 2**32
    return h

assert gnu("path") ^ gnu("pati") == 1
assert gnu("path") == gnu("pbSh") == gnu("pauG") != gnu("changed")
(work/"fn.s").write_text((here.parent/"callable/export.s").read_text().replace("EXPORT_NAME","path"))
subprocess.run(["as","-o","fn.o","fn.s"],cwd=work,check=True)
results = {}
for style in ("gnu","both"):
    src = work/(style+".so")
    subprocess.run(["ld","-shared","--hash-style="+style,"-soname","pbSh","-rpath",
                    "/long/available/original/path","fn.o","-o",src],cwd=work,check=True)
    data = bytearray(src.read_bytes())
    s = sections(data)
    table,copy,pool = (s[k] for k in (".dynsym",".data.rel.ro",".dynstr"))
    assert table[5] == 48 and copy[5] >= 48
    data[copy[4]:copy[4]+48] = data[table[4]:table[4]+48]
    struct.pack_into("<Q",data,tag(data,6),copy[3])
    selected = data.index(b"pbSh\x00",pool[4],pool[4]+pool[5])-pool[4]
    struct.pack_into("<I",data,table[4]+24,selected)
    src.write_bytes(data)
    report = {}
    for label,to in (("before",None),("matched","pauG"),("low_bit","pati"),("different","changed")):
        obj = src
        if to:
            mapping = work/"map"
            mapping.write_text("pbSh "+to+"\n")
            obj = work/(style+"-"+to+".so")
            subprocess.run([args.editor,"--remove-rpath","--rename-dynamic-symbols",mapping,
                            "--output",obj,src],check=True)
        native,linked = role(obj,False),role(obj,True)
        assert [k for k,v in linked.items() if v == 42] == [to or "pbSh"]
        assert [k for k,v in native.items() if v == 42] == ([] if label in ("low_bit","different") else ["path"])
        report[label] = {"loaded":native,"elected_section":linked}
        if label == "low_bit":
            common = bytearray(obj.read_bytes())
            at = sections(common)[".gnu.hash"][4]
            assert struct.unpack_from("<4I",common,at) == (2,1,1,6)
            mask = lambda h: (1 << (h % 64)) | (1 << ((h >> 6) % 64))
            struct.pack_into("<Q",common,at+16,mask(gnu("path")) | mask(gnu(to)))
            struct.pack_into("<II",common,at+24,1,1)
            assert struct.unpack_from("<I",common,at+32)[0] == (gnu("path") | 1)
            witness = work / (style+"-common.so")
            witness.write_bytes(common)
            mapped, section = role(witness,False),role(witness,True)
            assert [k for k,v in section.items() if v == 42] == [to]
            assert [k for k,v in mapped.items() if v == 42] == ["path"]
            report["low_bit_shared"] = {"loaded":mapped,"elected_section":section}
            # A one-bucket encoding also gives the sole ordinal one group.
            # Advertise its measured 32-byte size through its own section.
            struct.pack_into("<I",common,at,1)
            struct.pack_into("<QI",common,at+16,2**64-1,1)
            struct.pack_into("<II",common,at+28,gnu(to)|1,0)
            sh = struct.unpack_from("<Q",common,40)[0]
            stride,n = struct.unpack_from("<HH",common,58)
            [hh] = [sh+i*stride for i in range(n)
                    if struct.unpack_from("<I",common,sh+i*stride+4)[0] == 0x6ffffff6]
            struct.pack_into("<Q",common,hh+32,32)
            canonical = work / (style+"-one-bucket.so")
            canonical.write_bytes(common)
            one = {"loaded":role(canonical,False),"elected_section":role(canonical,True)}
            assert one == report["low_bit_shared"]
            report["low_bit_one_bucket"] = one
    results[style]=report
print(json.dumps(results,indent=2,sort_keys=True))
