"""Compare actual ELF string placement and Nix lookup across the old path-length boundary."""
from client import native

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("editor", type=Path)
p.add_argument("out", type=Path)
p.add_argument("--force-rpath", action="store_true")
args = p.parse_args()
editor = args.editor.resolve()
work = args.out.resolve()
work.mkdir()
here = Path(__file__).resolve().parent
suite = json.loads(gzip.decompress((here.parent / "requests.json.gz").read_bytes()))
def digest(data):
    return hashlib.sha256(data).hexdigest()
def dynamic(data):
    ph, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    segments = [struct.unpack_from("<II6Q", data, ph+i*stride) for i in range(count)]
    dyn, = [s for s in segments if s[0] == 2]
    tags = {}
    for pos in range(dyn[2], dyn[2]+dyn[5], 16):
        tag, val = struct.unpack_from("<QQ", data, pos)
        if not tag:
            break
        tags.setdefault(tag, []).append(val)
    addr, = tags[5]
    size, = tags[10]
    load, = [s for s in segments if s[0]==1 and s[3]<=addr and addr+size<=s[3]+s[5]]
    offset = load[2] + addr - load[3]
    pool = data[offset:offset+size]
    mode, = [code for code in (15, 29) if code in tags]
    index, = tags[mode]
    assert pool.index(0, index) >= index
    names = [pool[i:pool.index(0, i)] for i in tags[1]]
    return pool, index, pool[index:pool.index(0,index)].decode(), names, mode

records = []
for key, meta in suite["sources"].items():
    source = Path(meta["path"])
    before = source.read_bytes()
    assert digest(before)==meta["sha256"]
    provider = Path(meta["provider"])
    pool, old, text, needed, original_mode = dynamic(before)
    assert original_mode == 29
    dirs = text.split(":")
    assert dirs.count(str(provider.parent))==1
    origin = "$ORIGIN/providers"
    fit = ":".join(origin if v==str(provider.parent) else v for v in dirs)
    def padded(n):
        return fit.replace(origin, origin + "/"*(n-len(fit)))
    for label, request in [("fitting",fit),("minus-one",padded(len(text)-1)),("equal",padded(len(text))),
                           ("plus-one",padded(len(text)+1)),("growing",origin+":"+text)]:
        raw = request.encode()
        assert raw+b"\0" not in pool
        destdir = work/(key+"-"+label)
        destdir.mkdir()
        (destdir/"providers").mkdir()
        (destdir/"providers"/provider.name).symlink_to(provider)
        file = destdir/source.name
        flags = ["--force-rpath"] if args.force_rpath else []
        proc = subprocess.run([editor,*flags,"--set-rpath",request,"--output",file,source],capture_output=True,text=True,timeout=180)
        row = dict(target=key,case=label,old_bytes=len(text),requested_bytes=len(raw),status=proc.returncode,error=proc.stderr.strip())
        if proc.returncode==0:
            data = file.read_bytes()
            fresh, index, result, deps, mode = dynamic(data)
            assert mode == (15 if args.force_rpath else 29)
            file.chmod(0o755)
            status,stdout,via = native(file, key, provider, suite["sources"]["cli"]["path"])
            row.update(dynamic_tag=mode,old_pool=len(pool),new_pool=len(fresh),old_index=old,new_index=index,
                       old_pool_prefix_equal=fresh[:len(pool)]==pool,requested_exact=result==request,needed_equal=deps==needed,
                       original_text_in_final_pool=(text.encode()+b"\0" in fresh),
                       native=status,stdout=stdout,via_origin=via,sha256=digest(data))
        records.append(row)
    assert digest(source.read_bytes())==meta["sha256"]
print(json.dumps({"editor":digest(editor.read_bytes()),"cases":records},indent=2))
