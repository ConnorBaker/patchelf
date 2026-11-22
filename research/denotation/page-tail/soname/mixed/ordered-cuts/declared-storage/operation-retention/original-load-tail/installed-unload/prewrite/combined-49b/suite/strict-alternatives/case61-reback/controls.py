"""Run genuine file, Linux and glibc consumers on opposite sides of each placement."""
import gzip
import hashlib
from pathlib import Path
import runpy
import struct
import subprocess as sp
import sys
from unittest.mock import patch
from realize import image, roles

HERE=Path(__file__).resolve().parent
sha=lambda b: hashlib.sha256(b).hexdigest()
def cases(tmp,script,tool,env,lean):
    original=gzip.decompress((HERE.parents[1]/"61-cli-program-roles.elf.gz").read_bytes())
    assert sha(original)=="d20449905b04b382150bf2295539d9d2069c854cd7fe275b9fbcab91a20e208e"
    Elf=roles(script); src=tmp/"input"; out=tmp/"output"; probe=tmp/"proposal"
    old=Elf(original); dyn=old.ph[old.which(2)]; pool=old.sh[b".dynstr"][1]
    mark=original.index(b"/old\0",pool[4],pool[4]+pool[5]); va=pool[3]+mark-pool[4]
    stop=next(i+16 for i in range(0,dyn[5],16) if struct.unpack_from("<Q",original,dyn[2]+i)[0]==0)
    spans=[(dyn[3]+stop,dyn[5]-stop),(dyn[3]+stop,old.sh[b".dynamic"][1][5]-stop)]
    with patch.dict(sys.modules), patch.object(sys,"path",sys.path.copy()):
        sys.modules.pop("realize",None)
        native=runpy.run_path(str(HERE.parents[5]/"native-frame.py"))
    def live(path):
        path.chmod(0o755)
        return {mode:[sha(native[mode](path,lo,n)) for lo,n in spans] for mode in ["linux","glibc"]}
    result={}
    for opaque in [False,True]:
        variant="moved" if opaque else "none"
        b,model=image(original,script,variant); src.write_bytes(b)
        before=live(src)
        for name,extra in [("/x",[]),("/x",["--no-clobber-old-sections"]),("/new-and-long",[]),("/new-and-long",["--no-clobber-old-sections"])]:
            out.write_bytes(b"sentinel")
            r=sp.run([tool,"--set-rpath",name,*extra,"--output",out,src],env=env,capture_output=True,check=True)
            assert not r.stdout and not r.stderr and src.read_bytes()==b
            emitted=out.read_bytes(); fresh=Elf(emitted); active=fresh.sh[b".dynstr"][1]
            off=fresh.ph[fresh.which(0x6fffffb0)][2] if opaque else None
            if opaque: assert fresh.payload(0x6fffffb0)==b"/old\0"
            assert name.encode()+b"\0" in emitted[active[4]:active[4]+active[5]]
            assert b"/old\0" not in emitted[pool[4]:pool[4]+pool[5]]
            assert b"/old\0" not in emitted[active[4]:active[4]+active[5]]
            observed=live(out)
            assert observed==before
            if name=="/x" and not extra: assert emitted==model
            key=f"{variant} {name} {' '.join(extra)}".strip()
            result[key]=dict(original=sha(b),emitted=sha(emitted),size=len(emitted),active=[active[4],active[5]],
                      oldFixedHex=emitted[mark:mark+5].hex(),opaqueOffset=off,live=observed)
    # The same physical edit has opposite results when the old independent reader remains there.
    for tag,keep,quantum,exp in [("protected",True,None,None),("wrong",False,None,"OS-specific program payload"),
                        *(("none",False,n,"retained version requirements changed") for n in (4096,8192,16384,32768)),
                        ("none",False,65536,None)]:
        b,c=image(original,script,tag,keep,quantum=quantum)
        src.write_bytes(b); probe.write_bytes(c); out.write_bytes(b"sentinel")
        r=sp.run([env["LEAN_BIN"],"--run",HERE/"Selected.lean",src,probe,out,"default"],env=env,capture_output=True,text=True)
        assert "validate=true" in r.stdout and "viewDemand=Except.ok ()" in r.stdout
        assert (r.returncode==0)==(exp is None)
        if exp: assert exp in r.stderr and out.read_bytes()==b"sentinel"
        else: assert out.read_bytes()==c
        result[f"proposal {tag} {quantum}"]=dict(stdout=r.stdout.strip().splitlines(),refused=bool(r.returncode))
    # Register the same two dynamic records then remove their overlap while leaving the uniqueness error.
    slot=old.po+old.which(0x6474e550)*56; row=old.po+old.which(2)*56
    for n in [dyn[5],192,0]:
        b=bytearray(original); b[slot:slot+56]=b[row:row+56]
        for p in [row,slot]: struct.pack_into("<QQ",b,p+32,n,n)
        src.write_bytes(b); out.unlink(missing_ok=True)
        election=lean("--run","Reasons.lean",str(src)).strip().split(": ",1)[1]
        r=sp.run([tool,"--add-needed","libc.so.6","--output",out,src],env=env,capture_output=True,text=True)
        assert r.returncode and not out.exists() and src.read_bytes()==b and not r.stdout
        assert "expected one runtime DYNAMIC" in r.stderr
        assert ("retained program" in r.stderr)==(n==dyn[5])
        result[f"dupe {n}"]=dict(election=election,stderr=r.stderr.strip())
    return dict(source=sha(original),oldPool=[pool[4],pool[5]],oldMarker=mark,markerVA=va,spans=spans,cases=result)
