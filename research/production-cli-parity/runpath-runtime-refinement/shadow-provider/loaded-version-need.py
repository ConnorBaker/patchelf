"""Check i386 dependency replacement against the loader-selected version requirement."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
for arg in ("world", "editor", "reference", "qemu", "sysroot"):
    p.add_argument(arg,type=Path)
p.add_argument("--preload-controls",action="store_true",help="Run the same image with each versioned provider preloaded")
p.add_argument("--zero-count",action="store_true",help="Zero the elected VERNEEDNUM while preserving the actual chain")
a=p.parse_args()
def inspect(path):
    data=path.read_bytes()
    phoff=struct.unpack_from("<I",data,28)[0]
    size,count=struct.unpack_from("<HH",data,42)
    programs=[struct.unpack_from("<8I",data,phoff+i*size) for i in range(count)]
    def mapped(va):
        owners=[h for h in programs if h[0]==1 and h[2]//4096<=va//4096<(h[2]+h[5]+4095)//4096]
        h=owners[-1]
        assert h[4]==h[5] and h[1]%4096==h[2]%4096
        return h[1]+va-h[2]
    dynamic,=[h for h in programs if h[0]==2]
    rows={}
    for i in range(0,dynamic[4],8):
        tag,val=struct.unpack("<II",bytes(data[mapped(dynamic[2]+i+j)] for j in range(8)))
        if not tag:break
        assert tag not in rows
        rows[tag]=val
    pool=bytes(data[mapped(rows[5]+i)] for i in range(rows[10]))
    def name(index):
        return pool[index:pool.index(0,index)].decode()
    need=rows[0x6ffffffe]
    assert rows[0x6fffffff] in (0,1)
    ver,count,filename,aux,nxt=struct.unpack("<HHIII",bytes(data[mapped(need+i)] for i in range(16)))
    assert ver==1 and count==1 and nxt==0
    _,_,_,version,nxt=struct.unpack("<IHHII",bytes(data[mapped(need+aux+i)] for i in range(16)))
    assert nxt==0
    run=subprocess.run([a.qemu,"-L",a.sysroot,path],capture_output=True,env={"PATH":"/usr/bin:/bin"},timeout=20)
    result=dict(file=hashlib.sha256(data).hexdigest(),needed=name(rows[1]),index=rows[1],version_file=name(filename),
                version_index=filename,version=name(version),version_word=mapped(need+4),declared_groups=rows[0x6fffffff],guest=run.returncode,
                diagnostic=run.stderr.decode().strip())
    if a.preload_controls:
        result["preload"]={}
        for name in ("libchoice.so","other.so"):
            provider=path.parent/"a"/name
            for key,spelling in (("basename",name),("absolute",str(provider))):
                env_run=subprocess.run([a.qemu,"-L",a.sysroot,"-E","LD_LIBRARY_PATH="+str(provider.parent),
                                        "-E","LD_PRELOAD="+spelling,path],capture_output=True,
                                       env={"PATH":"/usr/bin:/bin"},timeout=20)
                result["preload"][name+"/"+key]=dict(status=env_run.returncode,error=env_run.stderr.decode().strip())
    return result
with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    shutil.copytree(a.world/"a",work/"a")
    src=work/"input"
    shutil.copy2(a.world/"operative",src)
    if a.zero_count:
        data=bytearray(src.read_bytes())
        # Exact input hash and tag distinguish this fixture intervention from a reader.
        assert hashlib.sha256(data).hexdigest()=="7bf3b27d2a055e11924bfaa19464ce1e25d27a96c094db690d151e8463b2e38d"
        assert struct.unpack_from("<II",data,0x6fcc)==(0x6fffffff,1)
        struct.pack_into("<I",data,0x6fd0,0)
        src.write_bytes(data)
    original=inspect(src)
    result={"source":original}
    for label,editor in (("candidate",a.editor),("upstream",a.reference)):
        dest=work/label
        res=subprocess.run([editor,"--replace-needed","libchoice.so","other.so","--output",dest,src],capture_output=True)
        row=dict(editor=hashlib.sha256(editor.read_bytes()).hexdigest(),status=res.returncode,diagnostic=res.stderr.decode().strip())
        if res.returncode==0:
            output=inspect(dest)
            row["emitted"]=output
            if output["needed"]!=output["version_file"]:
                repaired=bytearray(dest.read_bytes())
                struct.pack_into("<I",repaired,output["version_word"],output["index"])
                target=work/(label+"-retarget")
                target.write_bytes(repaired)
                target.chmod(0o755)
                row["retarget"]=inspect(target)
        result[label]=row
    assert inspect(src)==original and original["guest"]==35
    print(json.dumps(result,indent=2))
