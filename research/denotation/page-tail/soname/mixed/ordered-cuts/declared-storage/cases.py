"""Materialize exact object-width, owner-alias and backed-tail controls from registered case 77."""
from pathlib import Path
import hashlib
import os
import struct
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
MIXED = HERE.parent.parent
REQUEST = "$ORIGIN/../lib/long-directory-name"
MARK = 0xb7

def sha(data):
    return hashlib.sha256(data).hexdigest()

def make(dest):
    with tarfile.open(MIXED/"fixtures.tar.gz") as archive:
        base = archive.extractfile("base").read()
    assert sha(base)=="0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    cases = {}
    def put(name, data, width):
        (dest/name).write_bytes(data)
        cases[name] = width
    for width in [1,8,39,40,41,96,120,121]:
        b=bytearray(base)
        b[0xf0+24+4]=17
        struct.pack_into("<HQQ",b,0xf0+24+6,8,0x400210,width)
        put(f"width{width}",b,width)
    for label,width,marks in [("first",41,[160]),("last",41,[167]),("two",96,[160,200]),("equal",41,[160,176])]:
        data=bytearray((dest/f"width{width}").read_bytes())
        for n in marks:data[0x198+n]=MARK
        put(label,data,width)
    for kind,name in [(0,"peer-null"),(1,"peer-progbits"),(8,"peer-nobits")]:
        data=bytearray((dest/"width41").read_bytes())
        struct.pack_into("<H",data,60,12)
        struct.pack_into("<H",data,0xf0+24+6,11)
        struct.pack_into("<IIQQQQIIQQ",data,720+64*11,0,kind,2,0x400198,0x198,240,0,0,8,0)
        put(name,data,41)
        if kind==0:
            data[0x198+160]=MARK
            put("peer-null-mark",data,41)
    return cases

def fields(data):
    sh=struct.unpack_from("<Q",data,40)[0]
    n=struct.unpack_from("<H",data,60)[0]
    dyn,=[(k,row) for k in range(n) if (row:=struct.unpack_from("<IIQQQQIIQQ",data,sh+64*k))[1]==6]
    return sh+64*dyn[0],dyn[1][4],dyn[1][5]

def cli(work,sdk,lib,cases):
    env=os.environ|{"LEAN_PATH":str(lib)}
    results={}
    def run(args):
        return subprocess.run([sdk/"lean","--run",MIXED/"Run.lean",*args],
                              env=env,capture_output=True,text=True,timeout=60)
    for name,width in cases.items():
        file=work/name
        src=file.read_bytes()
        out=work/(name+".out")
        out.write_bytes(b"sentinel")
        result=run(["--output",out,"--set-rpath",REQUEST,file])
        row={"source":sha(src),"status":result.returncode,"diagnostic":result.stderr.strip().replace(str(work),"$WORK"),
             "sourceValid":run(["validate",file]).returncode==0,"output":sha(out.read_bytes())}
        if result.returncode:
            assert out.read_bytes()==b"sentinel"
        else:
            data=out.read_bytes()
            _,off,size=fields(data)
            row["declared"]=size
            row["valid"]=run(["validate",out]).returncode==0
            row["object"]=data[off+120:off+120+width].hex()
            processes=[]
            for image in [file,out]:
                image.chmod(0o755)
                code=("import ctypes,sys;lib=ctypes.CDLL(sys.argv[1]);"
                      "print(bytes((ctypes.c_ubyte*int(sys.argv[2])).in_dll(lib,'_start')).hex())")
                loaded=subprocess.check_output([sys.executable,"-IS","-c",code,image,str(width)],text=True).strip()
                status=subprocess.run([image],timeout=10).returncode
                processes.append([status,loaded])
            assert row["valid"] and processes[0]==processes[1] and processes[0]==[53,row["object"]],name
            row["process"]=processes
        results[name]=row
    return results

def probes(work,sdk,lib):
    env=os.environ|{"LEAN_PATH":str(lib)}
    def run(main,*args):
        return subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/main,*args],
                                       cwd=work,env=env,text=True).strip().splitlines()
    observations={}
    for name in ["width41","equal","first","peer-null","peer-null-mark"]:
        observations[name]=run("StorageControls.lean",work/name)
    for width in (41,96):
        file=work/f"width{width}"
        output=work/f"width{width}.out"
        partial=work/f"unaligned{width}"
        data=bytearray(output.read_bytes())
        sh,_,_=fields(data)
        struct.pack_into("<Q",data,sh+32,120+width)
        partial.write_bytes(data)
        observations[f"unaligned{width}"]={
            "source":sha(file.read_bytes()),"supplied":sha(data),
            "occurrencesAndBytes":run("Observe.lean",file,partial,output),
            "completeMover":run("MoveProbe.lean",file,partial)}
    independent=bytearray((work/"peer-null.out").read_bytes())
    independent[0x198+160]=MARK
    proposed=work/"peer-physical-only"
    proposed.write_bytes(independent)
    observations["physicalOnly"]={"sha":sha(independent),"occurrencesAndBytes":run("Observe.lean",work/"peer-null-mark",proposed)}
    return observations

def representation(work,sdk,lib):
    env=os.environ|{"LEAN_PATH":str(lib)}
    base=work/"width41"
    compact=work/"compact-source"
    data=bytearray(base.read_bytes())
    sh,_,_=fields(data)
    struct.pack_into("<Q",data,sh+32,160)
    compact.write_bytes(data)
    answer={}
    for alt in [work/"first",compact]:
        lines=subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run",HERE/"Representation.lean",base,alt],
                                      env=env,text=True).splitlines()
        answer[alt.name]={"original":sha(base.read_bytes()),"alternative":sha(alt.read_bytes()),"readers":lines}
    return answer
