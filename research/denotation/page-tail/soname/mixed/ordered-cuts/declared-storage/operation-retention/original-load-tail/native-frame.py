"""Compare the whole original LOAD tail in live Linux and glibc processes."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import runpy
import signal
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REACHED = HERE.parent/"reached-byte"
abi = runpy.run_path(str(REACHED/"realize.py"))
public = runpy.run_path(str(REACHED/"replay.py"))


def linux(file, va, length):
    """Read the child's new image at the exec stop before its first instruction."""
    libc = ctypes.CDLL(None,use_errno=True)
    pid = os.fork()
    if pid == 0:
        if libc.ptrace(0,0,None,None) != 0:
            os._exit(125)
        os.execl(file,str(file))
    try:
        _,status = os.waitpid(pid,0)
        assert os.WIFSTOPPED(status) and os.WSTOPSIG(status)==signal.SIGTRAP, status
        aux = dict(struct.iter_unpack("=QQ",Path(f"/proc/{pid}/auxv").read_bytes()))
        base = aux[9] - struct.unpack_from("<Q",file.read_bytes(),24)[0]
        with open(f"/proc/{pid}/mem","rb",buffering=0) as mem:
            result = os.pread(mem.fileno(),length,base+va)
            assert len(result)==length
        return result
    finally:
        try:
            os.kill(pid,signal.SIGKILL)
            os.waitpid(pid,0)
        except ProcessLookupError:
            pass


def glibc(file, va, length):
    script = """import ctypes as c,sys
h=c.CDLL(sys.argv[1])
ptr=c.POINTER(c.c_size_t)()
p=c.CDLL(None)
p.dlinfo.argtypes=[c.c_void_p,c.c_int,c.c_void_p]
assert p.dlinfo(h._handle,2,c.byref(ptr))==0
sys.stdout.buffer.write(c.string_at(ptr[0]+int(sys.argv[2]),int(sys.argv[3])))
"""
    return subprocess.check_output([sys.executable,"-IS","-c",script,file,str(va),str(length)])


def interval(b):
    _, seg = next((i,p) for i,p in abi["headers"](b)[0] if p[0]==1)
    o,va,files,mem = seg[2],seg[3],seg[5],seg[6]
    assert seg[1] == 5 and 0 < files < mem and (o+files-1)//4096==(o+mem-1)//4096
    return va+files,o+files,mem-files


def check(archive, tmp):
    editor=tmp/"editor"
    with editor.open("wb") as out:
        subprocess.run(["zstd","-qdc",archive],stdout=out,check=True)
    assert public["sha"](editor.read_bytes())==public["NATIVE"]
    editor.chmod(0o700)
    fs=tmp/"originals"
    fs.mkdir()
    runpy.run_path(str(HERE.parent.parent/"cases.py"))["make"](fs)
    b=bytearray((fs/"width96").read_bytes())
    assert b[304]==1
    b[304]=0
    lib=tmp/"lib/long-directory-name"
    lib.parent.mkdir()
    subprocess.run(["cc","-shared","-fPIC","-nostdlib","-x","c","-","-o",lib],
                   input="int package_observation = 917;",text=True,check=True)
    bin_dir=tmp/"bin"
    bin_dir.mkdir()
    source=bin_dir/"source"
    source.write_bytes(b)
    source.chmod(0o755)
    va,off,n=interval(b)
    before=[linux(source,va,n),glibc(source,va,n)]
    assert before==[bytes(b[off:off+n]),bytes(n)]
    raw={}
    for op in ["set-rpath","add-needed"]:
        output=bin_dir/op
        subprocess.run([editor,"--"+op,public["REQ"],"--output",output,source],check=True)
        raw[op]=output.read_bytes()
    layouts={"set-rpath":raw["set-rpath"],"add-needed":abi["add_layout"](b,raw["add-needed"],raw["set-rpath"],public["REQ"])}
    results={}
    for op, image in layouts.items():
        assert interval(image)==(va,off,n)
        assert len(image)>=off+n
        # Retain exactly the source projection on this elected RX backing.
        restored=bytearray(image)
        restored[off:off+n]=before[0]
        for kind,candidate in [("targeted",abi["tail"](b,image)),("entire",restored)]:
            output=bin_dir/(op+"-"+kind)
            output.write_bytes(candidate)
            output.chmod(0o755)
            after=[linux(output,va,n),glibc(output,va,n)]
            changes=[[j for j in range(n) if old[j]!=new[j]] for old,new in zip(before,after)]
            if kind=="entire":
                assert changes==[[],[]]
            else:
                assert len(changes[0])==102 and not changes[1]
            obs=public["results"](editor,output)
            assert obs["linux"]==53 and obs["glibc"]["byte"]==0
            assert obs["glibc"]["object96"]==bytes(b[0x210:0x270]).hex()
            if op=="add-needed":
                assert obs["glibc"]["provider"]==[917,"long-directory-name"]
                assert obs["declaredAndMapped"]==[[1,public["REQ"].decode()]]+public["roles"](source)
            else:
                assert obs["declaredAndMapped"]==[[14,"libsample.so"],[29,public["REQ"].decode()]]
            results[op+"-"+kind]={"output":obs["sha"],"size":len(candidate),"different":[len(c) for c in changes],
                "firstVA":[va+c[0] if c else None for c in changes],
                "tailSHA":[public["sha"](x) for x in after],"startup":obs["linux"],"provider":obs["glibc"]["provider"],
                "oldPathLiterals":bytes(candidate).count(b"/original/long")}
    # Put a valid, newly elected section directory back inside the old RX tail.
    # Restoring the original values there conflicts with the new directory.
    swapped = bytearray(layouts["set-rpath"])
    old_dir = struct.unpack_from("<Q",b,40)[0]
    fresh_dir = struct.unpack_from("<Q",swapped,40)[0]
    stride, count = struct.unpack_from("<HH",swapped,58)
    size = stride*count
    assert off <= old_dir and old_dir+size <= off+n
    swapped[old_dir:old_dir+size]=swapped[fresh_dir:fresh_dir+size]
    struct.pack_into("<Q",swapped,40,old_dir)
    file=bin_dir/"live-directory"
    file.write_bytes(swapped)
    file.chmod(0o755)
    active=public["roles"](file)
    subprocess.run([editor,"validate",file],check=True,capture_output=True)
    assert active==[[14,"libsample.so"],[29,public["REQ"].decode()]]
    corrupt=bytearray(swapped)
    corrupt[off:off+n]=before[0]
    file.write_bytes(corrupt)
    reject=subprocess.run([editor,"validate",file],capture_output=True,text=True)
    assert reject.returncode!=0
    assert linux(file,va,n)==before[0] and glibc(file,va,n)==before[1]
    changed=[i for i in range(size) if swapped[old_dir+i]!=corrupt[old_dir+i]]
    assert changed
    different={"directory":old_dir,"size":size,"differingBytes":len(changed),
               "validBefore":public["sha"](swapped),"after":public["sha"](corrupt),
               "initialTailAgreesAfter":True,"validator":(reject.stderr.strip() or reject.stdout.strip()).replace(str(tmp),"$WORK")}
    # Equal overlap, with a real change elsewhere: a new same-width SONAME.
    same=bytearray(b)
    needle=b"libsample.so"
    assert same.count(needle)==1
    same=same.replace(needle,b"libsimple.so")
    assert same[old_dir:old_dir+size]==b[old_dir:old_dir+size]
    file.write_bytes(same)
    subprocess.run([editor,"validate",file],check=True,capture_output=True)
    assert linux(file,va,n)==before[0] and glibc(file,va,n)==before[1]
    assert public["roles"](file)==[[14,"libsimple.so"],[15,"/original/long"]]
    different["agreeingDirectorySoname"]=public["sha"](same)
    return {"source":public["sha"](b),"virtualStart":va,"fileStart":off,"size":n,"sourceTailSHA":[public["sha"](x) for x in before],"outputs":results,"liveDirectoryControl":different}


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-native-frame-") as tmp:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(tmp)),indent=2))
