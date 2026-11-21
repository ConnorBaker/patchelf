"""Exercise the original qualifier and independently reopened target on three ELF inputs."""
import argparse
import ctypes
import hashlib
import os
from pathlib import Path
import struct
import subprocess as sp
import tempfile

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for n in ["sdk","compiled","fitting","lower","bash"]:p.add_argument("--"+n,type=Path,required=True)
p.add_argument("--native",type=Path,help="exact 027b patchelf executable")
a=p.parse_args()
src=a.bash.resolve()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(src)=="7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
env=os.environ|{"LEAN_PATH":":".join(str(d.resolve()) for d in (a.compiled,a.fitting,a.lower))}
def run(m,*args):
    return sp.run([a.sdk.resolve()/"lean","--run",here/(m+".lean"),*args],env=env,capture_output=True)
with tempfile.TemporaryDirectory(prefix="ordinary-retained-controls-") as tmp:
    d=Path(tmp); dest=d/"output"; text="$ORIGIN/../lib"
    q=run("VerifyRetained",src,text,dest)
    assert q.returncode==0,q.stderr
    assert sha(dest)=="dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc"
    dest.write_bytes(b"sentinel")
    data=bytearray(src.read_bytes())
    # First Verneed of .gnu.version_r. Change only its first Vernaux.vna_name word.
    shoff=struct.unpack_from("<Q",data,40)[0];stride,count=struct.unpack_from("<HH",data,58)
    sections=[struct.unpack_from("<IIQQQQIIQQ",data,shoff+i*stride) for i in range(count)]
    ver,=[s for s in sections if s[1]==0x6ffffffe]
    header=ver[4]; aux=header+struct.unpack_from("<I",data,header+8)[0]
    field=aux+8; assert field==102408 and struct.unpack_from("<I",data,field)==(27988,)
    assert data[70360+28134:70360+28138]==b"lib\0"
    struct.pack_into("<I",data,field,28134); alias=d/"version-alias";alias.write_bytes(data)
    assert sha(alias)=="896d4f3461c3031fc36da0c09e026ff9237e183a44c21799533f31c0b6e53ce1"
    q=run("RetainedProbe",alias,text)
    assert q.returncode==0 and b"original checkedFromPlan: overwritten section version name" in q.stdout and b"actual MappedPathSet.check: retained version requirements changed" in q.stdout,q
    q=run("VerifyRetained",alias,text,dest)
    assert q.returncode!=0 and b"ordinary canonical selector" in q.stderr and dest.read_bytes()==b"sentinel",q
    source=d/"versionless.so"; c=d/"fixture.c"; c.write_text("int PKG_ID(void) { return 37; }\n")
    sp.run(["cc","-shared","-fPIC","-nostdlib","-Wl,--build-id=none","-Wl,--hash-style=both",
            "-Wl,-rpath,/some-long-directory/to-replace","-o",source,c],check=True)
    q=run("RetainedProbe",source,"$ORIGIN")
    assert q.returncode==0 and b"original checkedFromPlan: expected one duplicate" in q.stdout and b"actual MappedPathSet.check: accepted" in q.stdout,q
    q=run("VerifyRetained",source,"$ORIGIN",dest)
    assert q.returncode!=0 and b"retained original qualification: expected one duplicate" in q.stderr and dest.read_bytes()==b"sentinel",q
    if a.native:
        assert sha(a.native)=="24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"
        out=d/"ordinary.so"
        sp.run([a.native.resolve(),"--force-rpath","--set-rpath","$ORIGIN","--output",out,source],check=True)
        assert ctypes.CDLL(str(source)).PKG_ID()==37 and ctypes.CDLL(str(out)).PKG_ID()==37
        print("versionless source and ordinary output",sha(source),sha(out))
    print("PASS installed Bash, source version-name alias, versionless DSO; two preserved sentinels")
