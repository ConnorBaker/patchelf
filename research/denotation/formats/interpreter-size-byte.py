"""Check two legal RX LOAD extensions against live readers of its encoded size."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
rows = runpy.run_path(str(ROOT/"research/denotation/tests/growth/needed-prefix.py"))["rows"]
NAME = "x23456789012345678901234567890"


def check(work,args):
    source = args.original
    if not source:
        source = work/"simple"
        subprocess.run(["cc","-g","-O2","-Wl,-z,noexecstack",ROOT/"tests/simple.c","-o",source],check=True)
    raw = source.read_bytes()
    ph,_ = rows(raw)
    base,load = next((i,p) for i,p in ph if p[:2]==(1,5))
    spare = next(i for i,p in ph if p[0]==0x6474e550)
    _,interp = next((i,p) for i,p in ph if p[0]==3)
    system = os.fsdecode(raw[interp[2]:interp[2]+interp[5]-1])
    tail = load[2]+load[5]
    width = len(NAME)+1
    later = tail+256-width
    assert 0 < interp[5] < width and load[5]%256+width<256
    probe = work/"probe.so"
    subprocess.run(["cc","-shared","-fPIC",HERE/"interpreter-size-byte.c","-ldl","-o",probe],check=True)
    def guest(file,target,size,delta):
        section = subprocess.run(["readelf","-p",".interp",file],capture_output=True,check=True)
        assert os.fsencode(target) in section.stdout
        file.chmod(0o755)
        for eager in ({},{"LD_BIND_NOW":"1"}):
            env = {"LD_PRELOAD":str(probe),"TEST_INTERP":target}|eager
            if target==NAME:
                (work/NAME).symlink_to(system)
                env["TEST_UNLINK"]="1"
            try:
                p = subprocess.run([file],cwd=work,env=env,capture_output=True,check=True)
            finally:
                (work/NAME).unlink(missing_ok=True)
            byte = load[5]>>(8*delta)&255
            assert p.stdout==f"p_filesz={size} delta={delta} byte={byte} registered=1\nHello World\n".encode()
    for delta,pos in [(0,later),(1,tail)]:
        data = bytearray(raw)
        offset = base+32+delta
        va = load[3]+offset-load[2]
        struct.pack_into("<IIQQQQQQ",data,spare,0x60000042,4,offset,va,va,1,1,1)
        src,prefix,out = work/"source",work/("offer"+str(delta)+"-"),work/"public"
        src.write_bytes(data)
        guest(src,system,load[5],delta)
        evaluated = subprocess.run([args.lean,"--run",HERE/"InterpSizeSupply.lean",src,NAME,prefix],
                                   check=True,capture_output=True,text=True).stdout
        for i in (tail,later):
            assert f"{i} typed=true admitted={str(i==pos).lower()}" in evaluated,evaluated
        witness = Path(str(prefix)+str(pos))
        guest(witness,NAME,pos+width-load[2],delta)
        out.write_bytes(b"previous")
        public = subprocess.run([args.tool,"--print-interpreter","--set-interpreter",NAME,"--output",out,src],capture_output=True)
        assert public.stdout == os.fsencode(system)+b"\n"
        if args.tail_only and delta==0:
            assert public.returncode==1 and out.read_bytes()==b"previous"
        else:
            assert public.returncode==0,public.stderr
            elected = next(p for _,p in rows(out.read_bytes())[0] if p[0]==3)
            assert out.read_bytes()==witness.read_bytes() and elected[2]==pos
            guest(out,NAME,pos+width-load[2],delta)
        print(evaluated.rstrip(),f"subscribed byte {delta}, public exit {public.returncode}",sep="\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for option in ("lean","tool","original"):
        p.add_argument("--"+option,type=lambda s:Path(s).resolve(),required=option!="original")
    p.add_argument("--tail-only",action="store_true",help="check the original two-position selector")
    with TemporaryDirectory(prefix="elf-interpreter-size.") as work:
        check(Path(work),p.parse_args())
