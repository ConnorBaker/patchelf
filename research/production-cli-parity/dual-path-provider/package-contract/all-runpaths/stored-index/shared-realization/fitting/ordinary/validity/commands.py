"""Distinguish the normal public outcomes on a new real declared-range overlap."""
from argparse import ArgumentParser
import hashlib
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

cli=ArgumentParser(description=__doc__)
for name in ("bash","native","upstream"):cli.add_argument("--"+name,required=True,type=Path)
cli.add_argument("--receipt",type=Path)
a=cli.parse_args()
digest=lambda b:hashlib.sha256(b).hexdigest()
with TemporaryDirectory(prefix="patchelf-declared-range-") as tmp:
    d=Path(tmp)
    native=a.native
    if native.suffix==".zst":
        with (d/"editor").open("wb") as f:subprocess.run(["zstd","-dc",native],check=True,stdout=f)
        native=d/"editor";native.chmod(0o700)
    assert digest(native.read_bytes())=="24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768"
    assert digest(a.upstream.read_bytes())=="48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
    b=bytearray(a.bash.read_bytes())
    assert digest(b)=="7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519"
    base,=struct.unpack_from("<Q",b,40)
    stride,count=struct.unpack_from("<HH",b,58)
    i,=[i for i in range(base,base+stride*count,stride) if struct.unpack_from("<I",b,i+4)==(6,)]
    assert struct.unpack_from("<Q",b,i+32)==(560,)
    struct.pack_into("<Q",b,i+32,576)
    source=d/"source";source.write_bytes(b)
    results={}
    for key,exe in [("selected",native),("upstream",a.upstream)]:
        dest=d/key;dest.write_bytes(b"sentinel")
        result=subprocess.run([exe,"--force-rpath","--set-rpath","$ORIGIN/../lib","--output",dest,source],capture_output=True)
        assert source.read_bytes()==b
        data=dest.read_bytes()
        diagnostic=result.stderr.decode().strip()
        if key=="selected":
            assert result.returncode==1 and data==b"sentinel" and diagnostic=="patchelf: validate: output sections overlap each other or the section header table"
        else:
            assert result.returncode==0 and digest(data)=="d0a2d9a082b05cab154929c69cdb923d05742d936a672cf9a2b7a303bd73c6ed"
        results[key]={"source":digest(b),"editor":digest(exe.read_bytes()),"exit":result.returncode,"diagnostic":diagnostic,"destination":digest(data)}
if a.receipt:a.receipt.write_text(json.dumps(results,indent=2)+"\n")
print(json.dumps(results))
