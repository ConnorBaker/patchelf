"""Compare start advancement with the normal remover on the frozen runtime-live AArch64 DSO."""
from pathlib import Path
import hashlib
import json
import struct
import subprocess
import sys

source, observer, editor, upstream, work = [Path(p).resolve() for p in sys.argv[1:6]]
grid = sys.argv[6:] == ["--grid"]
assert grid or len(sys.argv) == 6
work.mkdir()
b = source.read_bytes()
phoff, shoff = struct.unpack_from("<QQ", b, 32)
pe, pn, se, sn = struct.unpack_from("<HHHH", b, 54)
programs = [phoff+i*pe for i in range(pn)]
sections = [shoff+i*se for i in range(sn)]
ph_fmt = "<II6Q"
sh_fmt = "<IIQQQQIIQQ"
[ph] = [i for i in programs if struct.unpack_from(ph_fmt, b, i)[0] == 2]
[sh] = [i for i in sections if struct.unpack_from(sh_fmt, b, i)[1] == 6]
_, _, off, va, pa, seglen, memlen, _ = struct.unpack_from(ph_fmt, b, ph)
shdr = struct.unpack_from(sh_fmt, b, sh)
assert va == pa == shdr[3] and off == shdr[4] and seglen == memlen == shdr[5]
assert struct.unpack_from("<Q", b, off)[0] == 29
assert va % 16 == 0 and seglen > 32
symtabs = [struct.unpack_from(sh_fmt, b, i) for i in sections if struct.unpack_from(sh_fmt, b, i)[1] == 2]
shstr = struct.unpack_from(sh_fmt, b, sections[struct.unpack_from("<H", b, 62)[0]])
def string(data, at):
    return data[at:data.index(0, at)]
[got] = [s for i in sections if string(b, shstr[4]+(s:=struct.unpack_from(sh_fmt,b,i))[0]) == b".got"]
assert struct.unpack_from("<Q", b, got[4])[0] == va
owned = []
for syms in symtabs:
    symnames = struct.unpack_from(sh_fmt, b, sections[syms[6]])
    for i in range(syms[4], syms[4]+syms[5], syms[9]):
        n, info, _, idx, value, size = struct.unpack_from("<IBBHQQ", b, i)
        if (idx == sections.index(sh) and info & 15 == 3) or string(b, symnames[4]+n) == b"_DYNAMIC":
            assert value == va
            owned.append(i+8)


def run(*args):
    p = subprocess.run(args, capture_output=True, text=True, timeout=15)
    return [p.returncode, p.stdout.strip(), p.stderr.strip().replace(str(work), "WORK")]


def read_rows(data, start, length):
    rows = []
    for pos in range(start, start+length-15, 16):
        tag, val = struct.unpack_from("<QQ", data, pos)
        if tag == 0:
            return rows
        rows.append([tag, val])
    raise ValueError("unterminated table")


def observe(path):
    data = path.read_bytes()
    assert struct.unpack_from("<QQ",data,32) == (phoff,shoff)
    assert struct.unpack_from("<HHHH",data,54) == (pe,pn,se,sn)
    assert [i for i in programs if struct.unpack_from(ph_fmt,data,i)[0] == 2] == [ph]
    assert [i for i in sections if struct.unpack_from(sh_fmt,data,i)[1] == 6] == [sh]
    [sym] = [s for i in sections if (s:=struct.unpack_from(sh_fmt,data,i))[1] == 11]
    pool = struct.unpack_from(sh_fmt,data,sections[sym[6]])
    assert sym[9] == 24 and sym[5] == 48
    idx = struct.unpack_from("<I",data,sym[4]+sym[9])[0]
    assert 0 < idx < pool[5]
    linked_name = string(data[pool[4]:pool[4]+pool[5]],idx).decode("ascii")
    _, _, pstart, addr, _, plen, _, _ = struct.unpack_from(ph_fmt, data, ph)
    sec = struct.unpack_from(sh_fmt, data, sh)
    return dict(sha=hashlib.sha256(data).hexdigest(), linked_ordinal_one=linked_name, mapped_name=run(observer,path),
                printed=run(editor,"--print-rpath",path),
                runtime=read_rows(data,pstart,plen), section=read_rows(data,sec[4],sec[5]),
                dynamic_address=addr, got_dynamic=struct.unpack_from("<Q",data,got[4])[0],
                symbol_dynamic=[struct.unpack_from("<Q",data,i)[0] for i in owned])


result = {"source": observe(source)}
rows = result["source"]["runtime"]
assert rows == result["source"]["section"]
survivors = [row for row in rows if row[0] not in (15,29)]
skip = 16 * (len(rows)-len(survivors))
assert 0 < skip < seglen
def realize(start, transport):
    out = bytearray(b)
    advance = start * 16
    stop = off + advance + 16 * len(survivors)
    assert stop + 16 <= off + seglen
    struct.pack_into("<5Q",out,ph+8,off+advance,va+advance,pa+advance,seglen-advance,memlen-advance)
    struct.pack_into("<3Q",out,sh+16,va+advance,off+advance,seglen-advance)
    for i,(tag,value) in enumerate(survivors):
        struct.pack_into("<QQ",out,off+advance+16*i,tag,value)
    struct.pack_into("<Q",out,stop,0)
    if transport:
        for i in [got[4],*owned]:
            struct.pack_into("<Q",out,i,va+advance)
    return out


if grid:
    [role] = [r for i in programs if (r:=struct.unpack_from(ph_fmt,b,i))[0] == 0x6ffea000]
    start, end = role[2], role[2]+role[5]
    result["alternatives"] = []
    for i in range(seglen//16-len(survivors)):
        generated = realize(i,True)
        path = work / str(i)
        path.write_bytes(generated)
        observed = observe(path)
        assert observed["runtime"] == observed["section"] == survivors
        assert observed["printed"][:2] == [0,""] and observed["mapped_name"][0] == 0
        result["alternatives"].append(dict(start=i, sha=observed["sha"],
            names=observed["mapped_name"] == result["source"]["mapped_name"],
            watched_original=b[start:end].hex(), watched_target=generated[start:end].hex(),
            opaque=b[start:end] == generated[start:end],
            owners=[observed["got_dynamic"],*observed["symbol_dynamic"]] == [observed["dynamic_address"]]*(1+len(owned))))
    dest = work / "native"
    dest.write_bytes(b"SENTINEL")
    result["normal"] = run(editor,"--remove-rpath","--output",dest,source)
    result["normal_destination"] = hashlib.sha256(dest.read_bytes()).hexdigest()
    if result["normal"][0]:
        assert dest.read_bytes() == b"SENTINEL"
    else:
        result["actual"] = observe(dest)
    print(json.dumps(result,indent=2))
    sys.exit(0)

normal = work / "ordinary"
assert run(editor,"--remove-rpath","--output",normal,source)[0] == 0
result["ordinary"] = observe(normal)
cpp = work / "upstream"
assert run(upstream,"--remove-rpath","--output",cpp,source)[0] == 0
result["upstream"] = observe(cpp)
for label, transport in [("headers",False),("owners",True)]:
    out = realize(skip//16,transport)
    path = work / label
    path.write_bytes(out)
    rec = observe(path)
    assert rec["runtime"] == rec["section"] == survivors
    assert rec["mapped_name"] == result["source"]["mapped_name"] and rec["mapped_name"][0] == 0
    assert rec["printed"][:2] == [0,""]
    assert out[off:off+skip] == b[off:off+skip]
    stop = off+16*len(rows)
    assert out[stop:off+seglen] == b[stop:off+seglen]
    assert rec["linked_ordinal_one"] == result["source"]["linked_ordinal_one"] == "stub"
    rec["changed_offsets"] = [i for i,(x,y) in enumerate(zip(b,out,strict=True)) if x!=y]
    again = work / (label + "-again")
    rec["repeat"] = run(editor,"--remove-rpath","--output",again,path)
    assert rec["repeat"][0] == 0 and again.read_bytes() == out
    setout = work / (label + "-reset")
    rec["reset"] = run(editor,"--set-rpath",result["source"]["printed"][1],"--output",setout,path)
    if rec["reset"][0] == 0:
        rec["reset_observation"] = observe(setout)
    result[label] = rec
if result["source"]["mapped_name"][1].endswith("name=stub"):
    assert result["ordinary"]["mapped_name"] == result["source"]["mapped_name"]
else:
    assert result["ordinary"]["mapped_name"] != result["source"]["mapped_name"]
print(json.dumps(result,indent=2))
