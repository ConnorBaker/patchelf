"""Run actual public cache build/invalidation on little-endian ELF64 upstream main and providers."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import struct
import subprocess
import tempfile

NOTE = b".note.nixos.ldcache"


def directory(data):
    assert data[:6] == b"\x7fELF\x02\x01"
    h = struct.unpack_from("<HHIQQQIHHHHHH",data,16)
    pt,st = h[4:6]
    programs = [(at,struct.unpack_from("<II6Q",data,at)) for at in range(pt,pt+56*h[9],56)]
    sections = [(at,struct.unpack_from("<II4QII2Q",data,at)) for at in range(st,st+64*h[11],64)]
    strings = sections[h[12]][1]
    raw = data[strings[4]:strings[4]+strings[5]]
    names = {raw[s[0]:].split(b"\0",1)[0]:(i,at,s) for i,(at,s) in enumerate(sections)}
    return h,programs,names


def check(editor, fixture, work):
    def run(args,env=None):
        return subprocess.run(args,capture_output=True,env=env)
    provider = work/"providers"
    provider.mkdir()
    for lib in ("libfoo.so","libbar.so"):
        shutil.copy2(fixture/lib,provider/lib)
    alternative = work/"alternate"
    alternative.symlink_to(provider,target_is_directory=True)
    original = work/"program"
    subprocess.run([editor,"--set-rpath",provider,"--output",original,fixture/"main"],check=True)
    original.chmod(0o755)
    probe = work/"probe.so"
    subprocess.run(["cc","-shared","-fPIC",Path(__file__).with_name("gnu-notes.c"),"-o",probe],check=True)
    def execute(file):
        return run([file],{**os.environ,"LD_LIBRARY_PATH":str(provider),"LD_PRELOAD":str(probe)})
    original_guest = execute(original)
    assert original_guest.returncode==46 and b"GNU 3 " in original_guest.stderr
    outcomes={}
    src,dst=work/"source",work/"issued"
    def issue(label,data,build,error=None):
        src.write_bytes(data);src.chmod(0o755)
        dst.write_bytes(b"prior");dst.chmod(0o755)
        cmd=["--build-resolution-cache"] if build else ["--set-rpath",alternative]
        p=run([editor,*cmd,"--output",dst,src])
        row={"status":p.returncode,"stderr":p.stderr.decode().strip()}
        assert not p.stdout, (label,p.stdout)
        if error is not None:
            assert p.returncode and error in row["stderr"] and dst.read_bytes()==b"prior",(label,row)
        else:
            assert p.returncode==0,(label,row)
            data=dst.read_bytes()
            observed = execute(dst)
            row["guest"]=observed.returncode
            assert observed.stderr==original_guest.stderr,(label,observed.stderr,original_guest.stderr)
            assert row["guest"]==46 and (NOTE in directory(data)[2])==build,(label,row)
        outcomes[label]=row
        return dst.read_bytes()

    raw=original.read_bytes();_,ps,_=directory(raw)
    ph,pr=next((i,p) for i,p in ps if p[0]==4 and p[7]<=4)
    for different in (False,True):
        b=bytearray(raw)
        struct.pack_into("<Q",b,ph+8,len(b))
        b.extend(raw[pr[2]:pr[2]+pr[5]])
        if different: b[len(raw)+20]^=1
        issue("shadow-different" if different else "shadow-equal",b,True,
              "shadowed retained NOTE" if different else None)
    for align in (0,8):
        b=bytearray(raw);struct.pack_into("<Q",b,ph+48,align)
        if align==8: struct.pack_into("<QQ",b,ph+32,40,40)
        issue("alignment-"+str(align),b,True,"no extensible PT_NOTE" if align==8 else None)
    tiny=work/"tiny";tiny.write_bytes(b"x")
    forged=work/"forged"
    subprocess.run(["objcopy","--add-section",os.fsdecode(NOTE)+"="+str(tiny),original,forged],check=True)
    issue("named-only-malformed",forged.read_bytes(),True,"already present")

    cached=issue("ordinary-build",raw,True)
    h,ps,ss=directory(cached);idx,base,s=ss[NOTE]
    assert issue("identical-rebuild",cached,True)==cached
    issue("drop-final-cache-after-GNU-notes",cached,False)
    _,ph=next((i,p) for i,p in ps if p[0]==4 and p[2]<=s[4]<p[2]+p[5])
    b=bytearray(cached);struct.pack_into("<QQ",b,base+24,ph[2],ph[5])
    issue("named-starts-with-GNU",b,True,"already present")
    b=bytearray(cached);dlen=struct.unpack_from("<I",b,s[4]+4)[0];b[s[4]+20+dlen-1]=33
    issue("invalid-first-runtime-descriptor",b,True,"already present")

    for label,pos,size in [("elf-header",0,64),("program-table",h[4],56*h[9]),("section-table",h[5],64*h[11])]:
        b=bytearray(cached);struct.pack_into("<QQ",b,base+24,pos,size)
        issue("overlap-"+label,b,False,"owner")
    _,comment,_=ss[b".comment"]
    for label,pos in [("section-link",40),("section-info",44)]:
        b=bytearray(cached);struct.pack_into("<I",b,comment+pos,idx)
        if pos==44:struct.pack_into("<Q",b,comment+8,0x40)
        issue(label,b,False,"another owner")
    _,_,sym=ss[b".symtab"]
    for label,index,address,error in [("symbol-section",idx,s[3],"another owner"),
           ("symbol-first-byte",0xfff1,s[3],"another reader"),("symbol-left-neighbor",0xfff1,s[3]-1,None)]:
        b=bytearray(cached);struct.pack_into("<BBHQQ",b,sym[4]+24+4,1,0,index,address,1)
        issue(label,b,False,error)
    b=bytearray(cached);struct.pack_into("<QQQ",b,base+16,s[3]-1,s[4]-1,s[5]+1)
    issue("partial-preceding-GNU-note",b,False,"foreign note")
    return {"editor":hashlib.sha256(editor.read_bytes()).hexdigest(),
            "original_fixture":hashlib.sha256((fixture/"main").read_bytes()).hexdigest(),
            "original_mapped_GNU_records":original_guest.stderr.decode().splitlines(),"cases":outcomes}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor",type=Path)
    parser.add_argument("fixture",type=Path,help="upstream tests directory containing main, libfoo.so and libbar.so")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        print(json.dumps(check(args.editor.resolve(),args.fixture.resolve(),Path(d)),indent=2))
