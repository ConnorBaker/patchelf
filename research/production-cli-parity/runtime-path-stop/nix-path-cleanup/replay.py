"""Compare Nix reference retention on independently generated, callable AArch64 DSOs."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ("cpp","baseline","candidate","scanner","store_path","work"):
    parser.add_argument(key,type=Path)
a=parser.parse_args()
work=a.work.resolve()
work.mkdir(exist_ok=True)
assert not any(work.iterdir())
store=str(a.store_path)
key=a.store_path.name.split("-")[0]
assert store.startswith("/nix/store/") and len(key)==32 and all(c in "0123456789abcdfghijklmnpqrsvwxyz" for c in key)
old=store+"/path"
new="$ORIGIN/new"
def run(*args):
    return subprocess.check_output(args,cwd=work,text=True)
def sections(data):
    base=struct.unpack_from("<Q",data,40)[0]
    step,n,index=struct.unpack_from("<HHH",data,58)
    entries=[struct.unpack_from("<IIQQQQIIQQ",data,base+i*step) for i in range(n)]
    tab=entries[index][4]
    return {bytes(data[tab+r[0]:data.index(0,tab+r[0])]).decode():r for r in entries}
def observed(path,export):
    data=path.read_bytes()
    sec=sections(data)
    sym=sec[".dynsym"]
    pool=sec[".dynstr"]
    symname=struct.unpack_from("<I",data,sym[4]+24)[0]+pool[4]
    assert data[symname:data.index(0,symname)]==export.encode()
    answer=json.loads(run(sys.executable,here.parent/"compound-rename/callable/lookup.py",path,export))
    assert answer[export]==42
    count=data.count(key.encode())
    scanned=run(a.scanner,path,a.store_path.name).splitlines()
    assert scanned == ([a.store_path.name] if count else [])
    return dict(hash_count=count,nix_reference=bool(scanned),file_sha256=hashlib.sha256(data).hexdigest())
report={}
for label,export in (("disjoint","stub"),("suffix","path"),("last31",old[old.index(key)+1:]),
                     ("all32",old[old.index(key):]),("whole",old),("independent","stub")):
    asm=(here.parent/"compound-rename/callable/export.s").read_text().replace("EXPORT_NAME",'"'+export+'"')
    if label=="independent":
        asm += '\n.section .rodata,"a"\n.asciz "'+key+'"\n'
    (work/"fn.s").write_text(asm)
    run("as","fn.s","-o","fn.o")
    src=work/(label+".so")
    run("ld","-s","-shared","--hash-style=gnu","-soname",new,"-rpath",old,"fn.o","-o",src)
    source=observed(src,export)
    assert source["hash_count"]==(2 if label=="independent" else 1)
    results={"source":source}
    for role,editor in (("upstream",a.cpp),("baseline",a.baseline),("candidate",a.candidate)):
        out=work/(label+"-"+role+".so")
        run(editor,"--set-rpath",new,"--output",out,src)
        assert run(editor,"--print-rpath",out).strip()==new
        results[role]=observed(out,export)
    # On ordinary candidate output, only mask the formerly active full path
    # occurrence in linked .dynstr. Leave independent bytes and live export alone.
    out=work/(label+"-candidate.so")
    data=bytearray(out.read_bytes())
    s=sections(data)
    pool=s[".dynstr"]
    spelling=data.find(old.encode()+b"\0",pool[4],pool[4]+pool[5])
    assert spelling>=0
    start=spelling+len("/nix/store/")
    symbol=s[".dynsym"]
    lo=pool[4]+struct.unpack_from("<I",data,symbol[4]+24)[0]
    hi=lo+len(export.encode())+1
    free=next((pos for pos in range(start,start+32) if not lo<=pos<hi),None)
    if free is not None:
        data[free]=ord("X")
        witness=work/(label+"-witness.so")
        witness.write_bytes(data)
        assert run(a.candidate,"--print-rpath",witness).strip()==new
        assert not (lo<=free<hi)
        assert sum(x!=y for x,y in zip(data,out.read_bytes()))==1
        result=observed(witness,export)
        assert result["hash_count"]==int(label=="independent")
        results["one_byte_witness"]=result
    else:
        assert label in ("whole","all32")
    report[label]=results
print(json.dumps(report,indent=2,sort_keys=True))
