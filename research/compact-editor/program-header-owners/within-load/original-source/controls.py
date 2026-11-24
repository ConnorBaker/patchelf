"""Generate original GNU inputs and distinguish pool placement from row insertion."""
from pathlib import Path
import os
import runpy
import struct
import subprocess

HERE = Path(__file__).resolve().parent
support = runpy.run_path(str(HERE.parent/"check.py"))
elf, embed = support["elf"], support["embed"]
CASES = ["official","changed","equal","section","no-row","row-observer"]

def make_inputs(d):
    probe = support["compile_inputs"](d)
    (d/"watch.c").write_text('__attribute__((section(".adjacent_data"))) const unsigned char watch=0;\n')
    subprocess.run(["cc","-g","-O2","-nostdlib","-shared","-fPIC","-Wl,-Tpht-collision.ld",
                    "pht-collision.c","watch.c","-o","watch-src.so"],cwd=d,check=True)
    embed(d/"raw.so",d/"official.so")
    embed(d/"watch-src.so",d/"watched.so")
    for name,offset,section in [("changed",0,False),("equal",9,False),("section",9,True)]:
        support["watched"](d/"watched.so",d/(name+".so"),offset,section)
    b=bytearray((d/"official.so").read_bytes())
    ps,_,ns=elf(b)
    sh,dyn=ns[".dynamic"]
    ph=next(p for p,row in ps if row[0]==2)
    used=next(i+16 for i in range(0,dyn[5],16) if struct.unpack_from("<Q",b,dyn[4]+i)[0]==0)
    struct.pack_into("<QQ",b,ph+32,used,used)
    struct.pack_into("<Q",b,sh+32,used)
    (d/"no-row.so").write_bytes(b)
    b=bytearray((d/"watched.so").read_bytes())
    _,ss,ns=elf(b)
    sh,dyn=ns[".dynamic"]
    owner=next(i for i,(off,_) in enumerate(ss) if off==sh)
    for _,s in ss:
        if s[1] not in (2,11): continue
        for pos in range(s[4],s[4]+s[5],s[9]):
            start=ss[s[6]][1][4]+struct.unpack_from("<I",b,pos)[0]
            if b.startswith(b"watch\0",start):
                struct.pack_into("<HQQ",b,pos+6,owner,dyn[3],1)
    (d/"row-observer.so").write_bytes(b)
    return probe

def check_command(d,tool,probe):
    env=dict(os.environ,LD_LIBRARY_PATH=str(d))
    args=["--add-needed","libfoo.so"]
    for case in CASES:
        src=d/(case+".so")
        out=d/"out.so"
        before=support["observe"](env,probe,src)
        run=support["run"](tool,args,src,out)
        if case in ["no-row","row-observer"]:
            wanted=b"no spare DYNAMIC entries" if case=="no-row" else b"DYNAMIC prefix changes a retained reader"
            assert run.returncode==1 and wanted in run.stderr and out.read_bytes()==b"unpublished"
            print(case,run.stderr.decode().strip(),"destination intact")
        else:
            assert not run.returncode,run.stderr
            final=support["observe"](env,probe,out)
            same=elf(src.read_bytes())[0]==elf(out.read_bytes())[0]
            assert final[:4]==before[:4] and final[4]=="23" and same==(case in ["official","equal"])
            assert subprocess.check_output([tool,"--print-needed",out])==b"libfoo.so\n"
            print(case,"program table retained",same,"provider",final[4])

        if case in ["official","equal","no-row","row-observer"]:
            expected=(run.returncode,run.stdout,run.stderr,out.read_bytes())
            for pg in ["4096","65536"]:
                again=support["run"](tool,["--page-size",pg,*args],src,out)
                assert (again.returncode,again.stdout,again.stderr,out.read_bytes())==expected
            print(case,"public default/4096/65536 agree")
