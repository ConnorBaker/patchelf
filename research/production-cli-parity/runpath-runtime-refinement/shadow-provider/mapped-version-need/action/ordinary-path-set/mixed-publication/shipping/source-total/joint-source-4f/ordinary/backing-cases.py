"""Replay the public command using genuine package sources and an existing editor."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import tarfile
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for name in ("archive","editor","qemu","sysroot"):
    p.add_argument(name,type=Path)
p.add_argument("--proof", nargs=2, type=Path, metavar=("LEAN","PROOF_MODULE"))
a = p.parse_args()
with tempfile.TemporaryDirectory() as tmp, tarfile.open(a.archive) as arc:
    root = Path(tmp)
    (root/"a").mkdir()
    for name,output in [("both.so","VER_2"),("old.so","libchoice.so")]:
        (root/"a"/output).write_bytes(arc.extractfile(name).read())
    inp = arc.extractfile("one").read()
    assert hashlib.sha256(inp).hexdigest()=="654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
    (root/"b").mkdir()
    (root/"b/libchoice.so").write_bytes(arc.extractfile("old.so").read())
    cases = []
    for name in ("both-b","both-b.section","busy.section","allbusy.section","linux.section","hold.section"):
        data = bytearray(inp.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0"))
        sh = struct.unpack_from("<I",data,32)[0]
        if "." in name:
            assert struct.unpack_from("<I",data,sh+40+12)==(0x8000,)
            struct.pack_into("<I",data,sh+40+12,0x8001)
        if name in ("busy.section","allbusy.section","hold.section"): struct.pack_into("<I",data,0x4064,31)
        if name in ("allbusy.section","hold.section"): struct.pack_into("<I",data,0x4054,8)
        if name=="hold.section": struct.pack_into("<I",data,0x4044,42)
        if name=="linux.section": data[7]=3
        src=root/name
        src.write_bytes(data)
        src.chmod(0o755)
        for bind in ([],["-E","LD_BIND_NOW=1"]):
            observed = subprocess.run([a.qemu,"-L",a.sysroot,*bind,src],
                                      env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},capture_output=True)
            assert observed.returncode == 35, observed.stderr
        cases.append(src)
        out=root/"dest"
        out.write_bytes(b"sentinel")
        run=subprocess.run([a.editor,"--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so","VER_2",
                            "--output",out,src],capture_output=True)
        if name=="hold.section":
            assert run.returncode==1 and out.read_bytes()==b"sentinel",run
            print(name,"source-declined",run.stderr.decode().strip())
            continue
        assert run.returncode==0,run.stderr
        out.chmod(0o755)
        for eager in (False,True):
            cmd=[a.qemu,"-L",a.sysroot,*(["-E","LD_BIND_NOW=1"] if eager else []),out]
            guest=subprocess.run(cmd,env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},capture_output=True)
            assert guest.returncode==88,(cmd,guest.stderr)
        print(name,hashlib.sha256(out.read_bytes()).hexdigest(),"lazy/eager 88")
    if a.proof:
        lean,module = a.proof
        result=subprocess.run([lean,module],env=dict(os.environ,CASES=",".join(map(str,cases))),
                              capture_output=True,text=True,check=True)
        for path,line in zip(cases,result.stdout.splitlines(),strict=True):
            admitted = "dispatch and publication derived" in line
            assert admitted == (path.name not in ("both-b","hold.section")),line
            print(line.replace(str(root)+"/",""))
