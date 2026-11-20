"""Test application lookup when a path string also spells a loaded export."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for arg in ["lean", "upstream", "work"]:
    parser.add_argument("--"+arg, required=True, type=Path)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir()
old_path = "/long/available/original/path"
editors = {"lean":args.lean.resolve(), "upstream":args.upstream.resolve()}

def run(*argv):
    return subprocess.check_output(argv,cwd=work,text=True)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def structure(b):
    base=struct.unpack_from("<Q",b,40)[0]
    stride,count,strings=struct.unpack_from("<HHH",b,58)
    rows=[struct.unpack_from("<IIQQQQIIQQ",b,base+i*stride) for i in range(count)]
    tab=rows[strings][4]
    return {bytes(b[tab+r[0]:b.index(0,tab+r[0])]):r for r in rows}

def lookup(f,export):
    return json.loads(run(sys.executable,here/"lookup.py",f,export,"/new","stub","changed"))

report = {}
for shape, export in [("whole", old_path), ("suffix","path")]:
    asm = (here/"export.s").read_text().replace("EXPORT_NAME", '"'+export+'"')
    (work/"fn.s").write_text(asm)
    run("as","fn.s","-o","fn.o")
    for hash_style in ["sysv","gnu","both"]:
        prefix=shape+"-"+hash_style
        natural=work/(prefix+"-natural.so")
        run("ld","-shared","--hash-style="+hash_style,"-soname","stub","-rpath",old_path,"fn.o","-o",natural)
        raw=natural.read_bytes()
        sections=structure(raw)
        sym,shadow,dyn,pool=(sections[name] for name in [b".dynsym",b".data.rel.ro",b".dynamic",b".dynstr"])
        assert sym[5]==48 and shadow[5]>=sym[5]
        at=raw.index(old_path.encode()+b"\0",pool[4],pool[4]+pool[5])
        sym_name=struct.unpack_from("<I",raw,sym[4]+24)[0]
        assert pool[4]+sym_name==at+len(old_path)-len(export)
        image=bytearray(raw)
        image[shadow[4]:shadow[4]+48]=raw[sym[4]:sym[4]+48]
        [ptr]=[i for i in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from("<Q",image,i)[0]==6]
        struct.pack_into("<Q",image,ptr+8,shadow[3])
        same=work/(prefix+"-same.so")
        same.write_bytes(image)
        alt=raw.index(b"stub\0",pool[4],pool[4]+pool[5])-pool[4]
        struct.pack_into("<I",image,sym[4]+24,alt)
        split=work/(prefix+"-split.so")
        split.write_bytes(image)
        assert sum(a!=b for a,b in zip(same.read_bytes(),image))==1
        for original in [natural,same,split]:
            name=original.stem
            record=dict(source=sha(original.read_bytes()),lookup=lookup(original,export))
            assert record["lookup"][export]==42
            for editor,exe in editors.items():
                record[editor]={}
                for op,options,expected in [("set",["--set-rpath","/new"],"/new"),
                                            ("shrink",["--shrink-rpath"],"")]:
                    out=work/(name+"-"+editor+"-"+op+".so")
                    run(exe,*options,"--output",out,original)
                    path=run(exe,"--print-rpath",out).rstrip("\n")
                    result=lookup(out,export)
                    assert path==expected
                    if original==split and editor=="upstream":
                        assert result[export] is None
                    else:
                        assert result[export]==42
                    record[editor][op]=dict(sha=sha(out.read_bytes()),printed=path,lookup=result)
            report[name]=record
        # Reusing eight formerly active path bytes for a selected section
        # symbol affects the whole-string export but leaves its suffix intact.
        if hash_style=="sysv":
            rem=work/(prefix+"-removed.so")
            run(editors["lean"],"--remove-rpath","--output",rem,split)
            b=bytearray(rem.read_bytes())
            h=structure(b);ss=h[b".dynsym"];st=h[b".dynstr"]
            saved=b.index(old_path.encode()+b"\0",st[4],st[4]+st[5])
            assert lookup(rem,export)[export]==42
            struct.pack_into("<I",b,ss[4]+24,saved-st[4])
            b[saved:saved+8]=b"changed\0"
            reused=work/(prefix+"-reused.so")
            reused.write_bytes(b)
            seen=lookup(reused,export)
            assert seen[export]==(42 if shape=="suffix" else None)
            assert seen["changed"]==(42 if shape=="whole" else None)
            report[split.stem]["reuse"]=seen
print(json.dumps(report,indent=2))
