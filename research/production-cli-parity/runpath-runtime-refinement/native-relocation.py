"""Exercise the program-header-selected JMPREL binding on a real AArch64 executable."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

arg = argparse.ArgumentParser(description=__doc__)
for key in ("lean", "upstream", "out"):
    arg.add_argument("--"+key, type=Path, required=True)
arg.add_argument("--cc", default="cc")
args = arg.parse_args()
here = Path(__file__).resolve().parent
root = args.out.resolve()
root.mkdir(parents=True, exist_ok=False)
cc = shutil.which(args.cc)
if not cc:
    raise SystemExit("C compiler missing")
tools = {name: getattr(args, name).resolve() for name in ("lean", "upstream")}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def unpack(data, fmt, at):
    return struct.unpack_from("<"+fmt, data, at)
def create(caller, swap):
    data = bytearray(caller.read_bytes())
    assert data[4:6]==bytes([2,1]) and unpack(data,"H",18)[0]==183
    offset, = unpack(data,"Q",40)
    stride,count,ni = unpack(data,"HHH",58)
    rows = [unpack(data,"IIQQQQIIQQ",offset+i*stride) for i in range(count)]
    ns = rows[ni]
    names = data[ns[4]:ns[4]+ns[5]]
    sections = {bytes(names[row[0]:].split(b"\0",1)[0]).decode():row for row in rows}
    alt,jmp,dyn,sym,pool = [sections[k] for k in (".alternate",".rela.plt",".dynamic",".dynsym",".dynstr")]
    copied = data[jmp[4]:jmp[4]+jmp[5]]
    assert len(copied)<=alt[5] and alt[3]!=jmp[3]
    strings=data[pool[4]:pool[4]+pool[5]]
    slots={}
    for at in range(0,len(copied),24):
        _,info,_=unpack(copied,"QQq",at)
        name,=unpack(data,"I",sym[4]+(info>>32)*24)
        slots[bytes(strings[name:].split(b"\0",1)[0])] = (at,info)
    ia,a=slots[b"first_provider"]; ib,b=slots[b"second_provider"]
    assert a&0xffffffff==b&0xffffffff==1026 and a>>32 != b>>32
    if swap:
        struct.pack_into("<Q",copied,ia+8,b)
        struct.pack_into("<Q",copied,ib+8,a)
    data[alt[4]:alt[4]+len(copied)] = copied
    entries=range(dyn[4],dyn[4]+dyn[5],16)
    live=[e for e in entries if unpack(data,"q",e)[0]==23]
    assert len(live)==1 and unpack(data,"Q",live[0]+8)[0]==jmp[3]
    struct.pack_into("<Q",data,live[0]+8,alt[3])
    return data
def jmprel(data):
    offset,=unpack(data,"Q",32);stride,count=unpack(data,"HH",54)
    ph=[unpack(data,"IIQQQQQQ",offset+i*stride) for i in range(count)]
    (dyn,)=[p for p in ph if p[0]==2];tags={}
    for pos in range(dyn[2],dyn[2]+dyn[5],16):
        tag,val=unpack(data,"qQ",pos)
        if not tag: break
        tags[tag]=val
    address,length=tags[23],tags[2]
    (owner,)=[p for p in ph if p[0]==1 and p[3]<=address and address+length<=p[3]+p[5]]
    origin=owner[2]+address-owner[3]
    return {"address":address, "rows":[unpack(data,"QQq",i) for i in range(origin,origin+length,24)]}
def native(path,world):
    env={"PATH":"/usr/bin:/bin","LANG":"C","LD_LIBRARY_PATH":str(world)}
    values=[]
    for eager in (False,True):
        if eager: env["LD_BIND_NOW"]="1"
        command=subprocess.run([path],cwd=world,env=env,capture_output=True,timeout=10)
        values.append(command.returncode)
    return values
report={"executables":{k:digest(v) for k,v in tools.items()},"cases":{}}
for mode in ("now","lazy"):
    world=root/mode; world.mkdir()
    caller=world/"caller"; providers=world/"libboth.so"
    subprocess.run([cc,"-shared","-fPIC","-Wl,-soname,libboth.so","-o",providers,here/"providers.c"],check=True)
    subprocess.run([cc,"-Wl,--spare-dynamic-tags=1","-Wl,--build-id=none",f"-Wl,-z,{mode}",
                    "-o",caller,here/"caller.c","-L"+str(world),"-lboth"],check=True)
    assert native(caller,world)==[11,11]
    for swap in (False,True):
        case=f"{mode}-{'swap' if swap else 'copy'}"
        src=world/case;src.write_bytes(create(caller,swap));src.chmod(0o755)
        result={"source":digest(src),"source_native":native(src,world),"source_role":jmprel(src.read_bytes()),
                "control_native":native(caller,world),"provider_sha256":digest(providers),"writers":{}}
        assert result["source_native"]==([22,22] if swap else [11,11])
        for name,exe in tools.items():
            mid=world/(case+"-"+name+".middle");end=world/(case+"-"+name+".removed")
            unchanged=world/(case+"-"+name+".absent")
            stream=[]
            for flags,inp,out in [(["--remove-rpath"],src,unchanged),
                                 (["--set-rpath","$ORIGIN/lib"],src,mid),(["--remove-rpath"],mid,end)]:
                if not inp.exists():break
                run=subprocess.run([exe,*flags,"--output",out,inp],capture_output=True)
                rec={"exit":run.returncode,"stderr":run.stderr.decode(errors="replace")}
                if run.returncode==0:
                    assert out.is_file()
                    rec.update(output=digest(out),native=native(out,world),role=jmprel(out.read_bytes()))
                else: assert not out.exists()
                stream.append(rec)
            result["writers"][name]=stream
        assert digest(src)==result["source"]
        report["cases"][case]=result
(root/"native-relocation.json").write_text(json.dumps(report,indent=2)+"\n")
