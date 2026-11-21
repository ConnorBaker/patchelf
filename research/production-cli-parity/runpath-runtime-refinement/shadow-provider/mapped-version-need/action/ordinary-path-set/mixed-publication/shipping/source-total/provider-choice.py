"""Cross the provider occurrence chosen first with the last usable path window."""
from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tarfile
import tempfile

p=ArgumentParser(description=__doc__)
for key in ("fixture","editor","qemu","loader"):
    p.add_argument(key,type=Path)
p.add_argument("--lean",nargs=2,metavar=("LEAN","LEAN_PATH"))
args=p.parse_args()

def word(data,i):
    return struct.unpack_from("<I",data,i)[0]

def static_table(data):
    stride,count=struct.unpack_from("<HH",data,46)
    sections=[struct.unpack_from("<10I",data,word(data,32)+j*stride) for j in range(count)]
    (sym,)=(s for s in sections if s[1]==2)
    owner=sections[sym[6]]
    assert owner[1]==3
    return sym,owner

def names(data):
    table,owner=static_table(data)
    pool=data[owner[4]:owner[4]+owner[5]]
    starts=[word(data,i) for i in range(table[4],table[4]+table[5],table[9])]
    return [pool[i:pool.index(0,i)] for i in starts]

with tempfile.TemporaryDirectory() as tmp, tarfile.open(args.fixture) as kit:
    w=Path(tmp)
    original=kit.extractfile("one").read()
    assert sha256(original).hexdigest()=="654a6800286f303707c1319dacb1080dcd1a35090020a286aa6a270ed8a2dba3"
    src=bytearray(original.replace(b"$ORIGIN/a\0",b"$ORIGIN/b\0"))
    sym,owner=static_table(src)
    assert owner[4]==0x5000
    for j,i in [(5,8),(4,42)]:
        struct.pack_into("<I",src,sym[4]+j*sym[9],i)
    duplicate=src.copy()
    assert duplicate[0x501f:0x5029]==b"XXXXXXXXX\0"
    duplicate[0x501f:0x5025]=b"VER_2\0"
    assert names(src)==names(duplicate)
    (w/"lib").mkdir()
    shutil.copyfile(args.loader,w/"lib/ld-linux.so.2")
    for sub,lib,member in [("a","VER_2","both.so"),("b","libchoice.so","old.so")]:
        (w/sub).mkdir()
        (w/sub/lib).write_bytes(kit.extractfile(member).read())
    def guest(f):
        return [subprocess.run([args.qemu,"-L",w,*opts,f],cwd=w,env={"PATH":"/usr/bin:/bin","LC_ALL":"C"},
                               capture_output=True).returncode for opts in ([],["-E","LD_BIND_NOW=1"])]
    for label,data in [("single",src),("duplicate",duplicate)]:
        f=w/(label+".src")
        f.write_bytes(data)
        f.chmod(0o755)
        out=w/(label+".out")
        out.write_bytes(b"sentinel")
        cmd=subprocess.run([args.editor,"--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so",
                            "VER_2","--output",out,f],capture_output=True)
        before=guest(f)
        print(label,"source",sha256(data).hexdigest(),"guest",before,"command",cmd.returncode,cmd.stderr.decode().strip())
        assert before==[35,35] and f.read_bytes()==data
        if label=="single":
            assert cmd.returncode==0
            feasible=out.read_bytes()
            print("mapped path index",word(feasible,0x6f60))
        else:
            assert cmd.returncode==1 and out.read_bytes()==b"sentinel"
            out.write_bytes(feasible)
        assert names(out.read_bytes())==names(data)
        out.chmod(0o755)
        after=guest(out)
        print(label,"destination",sha256(out.read_bytes()).hexdigest(),"static names equal","guest",after)
        assert after==[88,88]
    # A different pair of requests shares the final "a" and NUL of each RUNPATH.
    # This source has no such provider occurrence in either original pool.
    assert b"a\0" not in src[0x1000:0x1000+41] and b"a\0" not in src[0x5000:0x5000+64]
    f=w/"suffix.src"
    f.write_bytes(src)
    f.chmod(0o755)
    out=w/"suffix.out"
    out.write_bytes(b"sentinel")
    cmd=subprocess.run([args.editor,"--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so",
                        "a","--output",out,f],capture_output=True)
    print("new provider a, ordinary",cmd.returncode,cmd.stderr.decode().strip())
    assert cmd.returncode==1 and out.read_bytes()==b"sentinel"
    shared=bytearray(feasible)
    for field,i in [(16216,29),(28504,39),(21924,39)]:
        struct.pack_into("<I",shared,field,i)
    (w/"a/a").write_bytes(kit.extractfile("both.so").read())
    out.write_bytes(shared)
    out.chmod(0o755)
    assert names(src)==names(shared)
    assert guest(f)==[35,35] and guest(out)==[88,88]
    assert subprocess.check_output([args.editor,"--print-needed",out]).strip()==b"a"
    assert subprocess.check_output([args.editor,"--print-rpath",out]).strip()==b"$ORIGIN/a"
    print("new provider a, source",sha256(src).hexdigest(),"destination",sha256(shared).hexdigest(),
          "path suffix indices 29 and 39; static names equal; guest",guest(out))
    for order in (("set","rename"),("rename","set")):
        current=f
        for step,label in enumerate(order):
            dest=w/(order[0]+"-"+str(step))
            dest.write_bytes(b"sentinel")
            edit=["--set-rpath","$ORIGIN/a"] if label=="set" else ["--replace-needed","libchoice.so","a"]
            call=subprocess.run([args.editor,*edit,"--output",dest,current],capture_output=True)
            print("suffix split command",order[0],step,label,call.returncode,call.stderr.decode().strip())
            if call.returncode:
                assert dest.read_bytes()==b"sentinel"
                break
            current=dest
    if args.lean:
        lean,imports=args.lean
        subprocess.run([lean,Path(__file__).with_name("ProviderChoiceReads.lean")],
                       env=dict(os.environ,LEAN_PATH=imports,PATH_STORAGE_CASES="\n".join(str(w/key) for key in ["single","duplicate","suffix"])),check=True)
        subprocess.run([lean,"-DwarningAsError=true",Path(__file__).with_name("SharedSuffix.lean")],
                       env=dict(os.environ,LEAN_PATH=imports,SHARED_SUFFIX_CASE=str(w/"suffix")),check=True)
