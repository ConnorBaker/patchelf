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
parser.add_argument("--short-counts",action="store_true",help="Vary declared DYNSYM and SysV hash extents independently while retaining the JMPREL demand")
parser.add_argument("--equivalent-versions",action="store_true",help="Give the second requirement the same version hash and name as the first, keeping its distinct index")
parser.add_argument("--sparse",action="store_true",help="Leave the original mapped bytes at the alternative location")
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
    if args.equivalent_versions:
        # Keep aux2's index 58 and its end marker; change only its version identity.
        common[0x55c0:0x55c4]=common[0x55b0:0x55b4]
        common[0x55c8:0x55cc]=common[0x55b8:0x55bc]
    if not args.sparse:
        common[0x55e0:0x55e4]=common[0x55a2:0x55a6]
    cases={}
    trials=[("disjoint",0x85e0,False,False),("overlap",0x85a2,False,False)]
    if args.sparse:
        trials=[("overlap",0x85a2,False,False)]
    if args.short_counts:
        trials=[("full",0x85a2,False,False),("section",0x85a2,True,False),
                ("hash",0x85a2,False,True),("both",0x85a2,True,True)]
    sht=scalar(common,32)
    stride,count=struct.unpack_from("<HH",common,46)
    dynsym,=[sht+i*stride for i in range(count) if scalar(common,sht+i*stride+4)==11]
    assert scalar(common,dynsym+20)==32 and scalar(common,dynsym+36)==16 and scalar(common,0x18c)==2
    assert scalar(common,0x5044)>>8==1
    for name,address,short_section,short_hash in trials:
        data=common.copy()
        struct.pack_into("<I",data,0x6fd8,address)
        if short_section:
            struct.pack_into("<I",data,dynsym+20,16)
        if short_hash:
            struct.pack_into("<I",data,0x18c,1)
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
        if args.short_counts:
            entry.update(dynsym_count=scalar(data,dynsym+20)//16,hash_count=scalar(data,0x18c),
                         jmprel_symbol=scalar(data,0x5044)>>8)
        if run.returncode:
            assert target.read_bytes()==b"sentinel"
        else:
            entry["after"]=observe(target)
            if address==0x85a2 and not args.sparse:
                alternate=bytearray(target.read_bytes())
                struct.pack_into("<I",alternate,0x6fd8,0x85e0)
                witness=work/"separate"
                witness.write_bytes(alternate)
                witness.chmod(0o755)
                entry["separate"]=observe(witness)
        assert source.read_bytes()==data
        cases[name]=entry
    print(json.dumps(dict(editor=sha(args.editor.read_bytes()),fixture=sha(original),cases=cases),indent=2))
