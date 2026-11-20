"""Compare overlapping and disjoint loader-selected version-symbol tables on matched binaries."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
for key in ("fixture","editor","qemu","sysroot"):
    parser.add_argument(key,type=Path)
args=parser.parse_args()
sha=lambda data: hashlib.sha256(data).hexdigest()
def scalar(data,offset):
    return struct.unpack_from("<I",data,offset)[0]
def observe(path):
    data=path.read_bytes()
    # Both test windows belong to the selected page VA 0x8000 backed at file 0x5000.
    version_va=scalar(data,0x6fd8)
    assert version_va in (0x85a2,0x85e0)
    version_index=struct.unpack_from("<H",data,0x5000+version_va-0x8000+2)[0]
    aux={}
    for record in (0x55b0,0x55c0):
        hash_,flags,index,name,next_=struct.unpack_from("<IHHII",data,record)
        label=data[0x5000+name:data.index(0,0x5000+name)].decode()
        aux[index]=dict(name=label,hash=hash_,flags=flags,next=next_)
    def read_name(index):
        return data[0x5000+index:data.index(0,0x5000+index)].decode()
    result=subprocess.run([args.qemu,"-L",args.sysroot,path],capture_output=True,
                          env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},timeout=20)
    return dict(file=sha(data),needed=read_name(scalar(data,0x6f58)),
                vn_file=read_name(scalar(data,0x55a4)),aux=aux,symbol1_index=version_index,
                symbol1_version=aux[version_index]["name"],guest=result.returncode,
                diagnostic=result.stderr.decode().replace(str(path),"$ELF").strip())

with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    (work/"a").mkdir()
    for source,name in (("old.so","libchoice.so"),("both.so","VER_2")):
        shutil.copy2(args.fixture/source,work/"a"/name)
    original=(args.fixture/"one").read_bytes()
    assert struct.unpack_from("<II",original,0x6fd4)==(0x6ffffff0,0x85e0)
    assert struct.unpack_from("<HH",original,0x55a0)==(1,2)
    common=bytearray(original)
    struct.pack_into("<H",common,0x55b6,8)
    struct.pack_into("<H",common,0x55c6,58)
    common[0x55e0:0x55e4]=common[0x55a2:0x55a6]
    cases={}
    for name,address in (("disjoint",0x85e0),("overlap",0x85a2)):
        data=common.copy()
        struct.pack_into("<I",data,0x6fd8,address)
        source=work/name
        source.write_bytes(data)
        source.chmod(0o755)
        before=observe(source)
        assert before["guest"]==35 and before["symbol1_version"]=="VER_1"
        target=work/(name+"-out")
        target.write_bytes(b"sentinel")
        target.chmod(0o755)
        run=subprocess.run([args.editor,"--replace-needed","libchoice.so","VER_2","--output",target,source],capture_output=True)
        entry=dict(before=before,status=run.returncode,diagnostic=run.stderr.decode().strip())
        if run.returncode:
            assert target.read_bytes()==b"sentinel"
        else:
            entry["after"]=observe(target)
            if name=="overlap":
                alternate=bytearray(target.read_bytes())
                struct.pack_into("<I",alternate,0x6fd8,0x85e0)
                witness=work/"separate"
                witness.write_bytes(alternate)
                witness.chmod(0o755)
                entry["separate"]=observe(witness)
        assert source.read_bytes()==data
        cases[name]=entry
    print(json.dumps(dict(editor=sha(args.editor.read_bytes()),fixture=sha(original),cases=cases),indent=2))
