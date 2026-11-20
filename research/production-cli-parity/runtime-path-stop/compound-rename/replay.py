"""Read linked and loaded names across ordinary path removal and symbol renaming."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

here = Path(__file__).resolve().parent
fixtures = here.parent.parent / "linked-path-extent-recovery/a2/declared-symbols/fixtures.py"
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--editor", required=True, type=Path)
p.add_argument("--work", required=True, type=Path)
args = p.parse_args()
work, editor = args.work.resolve(), args.editor.resolve()
work.mkdir()
subprocess.run([sys.executable,fixtures,work],check=True)
subprocess.run(["cc","-Wall","-Wextra","-Werror",here.parent/"public-symbol-choice/mapped-paths/path.c","-ldl","-o",work/"paths"],check=True)
mapping = work / "names"
mapping.write_text("stub changed\n")
remove = ["--remove-rpath"]
rename = ["--rename-dynamic-symbols", mapping]

def observations(file):
    b = file.read_bytes()
    sh = struct.unpack_from("<Q",b,40)[0]
    size,n = struct.unpack_from("<HH",b,58)
    rows = [struct.unpack_from("<IIQQQQIIQQ",b,sh+i*size) for i in range(n)]
    [sym] = [r for r in rows if r[1]==11]
    pool = rows[sym[6]]
    assert sym[9] == 24 and sym[5] == 48
    where = sym[4]+sym[9]
    index = struct.unpack_from("<I",b,where)[0]
    text = b[pool[4]+index:b.index(0,pool[4]+index,pool[4]+pool[5])]
    run = lambda *argv: subprocess.check_output(argv,text=True).strip()
    return (dict(linked=text.decode(), mapped=run(work/"app",file),
                 loadedPath=run(work/"paths",file), printed=run(editor,"--print-rpath",file), sha256=hashlib.sha256(b).hexdigest()),
            where,pool,[r for r in rows if r[1]==5])

def edit(src, suffix, flags, expected=True):
    out = work / (src.stem+"-"+suffix+".so")
    out.write_bytes(b"unchanged")
    cmd = subprocess.run([editor,*flags,"--output",out,src],capture_output=True,text=True)
    assert (cmd.returncode==0)==expected
    if expected:
        return out,observations(out)[0]
    assert out.read_bytes()==b"unchanged"
    return None,dict(returncode=cmd.returncode,diagnostic=cmd.stderr.strip())

report = {}
for label in ["runtime-live","aligned-shadow"]:
    src = work/(label+".so")
    original = observations(src)[0]
    removed, plain = edit(src,"removed",remove)
    renamed, rename_only = edit(src,"renamed",rename)
    _, combined = edit(src,"joint",remove+rename)
    _, sequential = edit(removed,"renamed",rename)
    _, reversed_order = edit(renamed,"removed",remove,expected=False)
    assert original["mapped"] == plain["mapped"] == rename_only["mapped"]
    assert plain["printed"] == combined["printed"] == "" and rename_only["linked"] == "changed"
    assert combined["mapped"] == sequential["mapped"] and combined["mapped"].endswith("name=<NoName>")
    _,field,pool,hashes = observations(removed)
    original_bytes = removed.read_bytes()
    data = bytearray(original_bytes)
    old = original["printed"].encode()+b"\0"
    at = data.index(old,pool[4],pool[4]+pool[5])
    new = b"changed\0"
    assert len(new) <= len(old)
    [sysv] = hashes
    assert struct.unpack_from("<II",data,sysv[4])==(1,2)
    struct.pack_into("<I",data,field,at-pool[4])
    data[at:at+len(new)] = new
    witness = work/(label+"-witness.so")
    witness.write_bytes(data)
    after = observations(witness)[0]
    assert original["loadedPath"] and after["loadedPath"] == combined["loadedPath"] == ""
    assert after["mapped"] == original["mapped"] and after["linked"]=="changed" and after["printed"]==""
    report[label] = dict(original=original,remove=plain,rename=rename_only,joint=combined,
                         removeThenRename=sequential,renameThenRemove=reversed_order,
                         witness=after,changedBytes=sum(x!=y for x,y in zip(original_bytes,data)))
print(json.dumps(report,indent=2))
