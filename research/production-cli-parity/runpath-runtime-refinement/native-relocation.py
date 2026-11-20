"""Exercise the program-header-selected runtime relocations on a real AArch64 executable."""
import argparse
import hashlib
import json
import resource
from pathlib import Path
import shutil
import struct
import subprocess

arg = argparse.ArgumentParser(description=__doc__)
for key in ("lean", "upstream", "out"):
    arg.add_argument("--"+key, type=Path, required=True)
arg.add_argument("--role", choices=["plt", "main", "relr"], default="plt")
arg.add_argument("--storage", choices=["alternate", "dynstr"], default="alternate")
arg.add_argument("--lld", type=Path, help="ld.lld supporting -z pack-relative-relocs for RELR")
arg.add_argument("--require-preserved", choices=["lean","upstream"])
arg.add_argument("--bias", type=int, default=0)
arg.add_argument("--cc", default="cc")
args = arg.parse_args()
resource.setrlimit(resource.RLIMIT_CORE, (0,0))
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
role_section, tag, size_tag, r_type = {
    "plt": (".rela.plt",23,2,1026),
    "main": (".rela.dyn",7,8,257),
    "relr": (".relr.dyn",36,35,None),
}[args.role]
def create(caller, swap):
    data = bytearray(caller.read_bytes())
    assert data[4:6]==bytes([2,1]) and unpack(data,"H",18)[0]==183
    offset, = unpack(data,"Q",40)
    stride,count,ni = unpack(data,"HHH",58)
    rows = [unpack(data,"IIQQQQIIQQ",offset+i*stride) for i in range(count)]
    ns = rows[ni]
    names = data[ns[4]:ns[4]+ns[5]]
    sections = {bytes(names[row[0]:].split(b"\0",1)[0]).decode():row for row in rows}
    alt,jmp,dyn,sym,pool = [sections[k] for k in (".alternate",role_section,".dynamic",".dynsym",".dynstr")]
    copied = data[jmp[4]:jmp[4]+jmp[5]]
    bias = args.bias
    if args.storage=="dynstr":
        alt = pool
        reserve = data[pool[4]:pool[4]+pool[5]].index(b"reserve_" + b"q"*1024)
        bias += ((pool[3]+reserve+16+7)//8)*8 - pool[3]
    assert bias>=0 and bias+len(copied)<=alt[5] and alt[3]+bias!=jmp[3]
    if r_type is not None:
        strings=data[pool[4]:pool[4]+pool[5]]
        slots={}
        for at in range(0,len(copied),24):
            _,info,_=unpack(copied,"QQq",at)
            name,=unpack(data,"I",sym[4]+(info>>32)*24)
            slots[bytes(strings[name:].split(b"\0",1)[0])] = (at,info)
        ia,a=slots[b"first_provider"]; ib,b=slots[b"second_provider"]
        assert a&0xffffffff==b&0xffffffff==r_type and a>>32 != b>>32
        if swap:
            struct.pack_into("<Q",copied,ia+8,b)
            struct.pack_into("<Q",copied,ib+8,a)
    data[alt[4]+bias:alt[4]+bias+len(copied)] = copied
    entries=range(dyn[4],dyn[4]+dyn[5],16)
    live=[e for e in entries if unpack(data,"q",e)[0]==tag]
    assert len(live)==1 and unpack(data,"Q",live[0]+8)[0]==jmp[3]
    struct.pack_into("<Q",data,live[0]+8,alt[3]+bias)
    return data
def runtime_role(data):
    offset,=unpack(data,"Q",32);stride,count=unpack(data,"HH",54)
    ph=[unpack(data,"IIQQQQQQ",offset+i*stride) for i in range(count)]
    (dyn,)=[p for p in ph if p[0]==2];tags={}
    for pos in range(dyn[2],dyn[2]+dyn[5],16):
        key,val=unpack(data,"qQ",pos)
        if not key: break
        tags[key]=val
    address,length=tags[tag],tags[size_tag]
    (owner,)=[p for p in ph if p[0]==1 and p[3]<=address and address+length<=p[3]+p[5]]
    origin=owner[2]+address-owner[3]
    fmt = "Q" if args.role=="relr" else "QQq"
    width = struct.calcsize("<"+fmt)
    assert length % width == 0
    return {"address":address, "rows":[unpack(data,fmt,i) for i in range(origin,origin+length,width)]}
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
    linker = []
    if args.storage=="dynstr":
        reserve = world/"reserve.c"
        reserve.write_text("int reserve_" + "q"*1024 + "(void){return 0;}\n")
        linker = ["-Wl,--export-dynamic", str(reserve)]
    if args.role=="relr":
        if args.lld is None:
            raise SystemExit("--role relr requires --lld /path/to/ld.lld")
        (world/"ld.lld").symlink_to(args.lld.resolve())
        linker.extend(["-B"+str(world), "-fuse-ld=lld", "-Wl,-z,pack-relative-relocs"])
    else:
        linker.append("-Wl,--spare-dynamic-tags=1")
    caller_src = here/("caller.c" if args.role=="plt" else "main-caller.c")
    subprocess.run([cc,*linker,"-Wl,--build-id=none",f"-Wl,-z,{mode}",
                    "-o",caller,caller_src,"-L"+str(world),"-lboth"],check=True)
    assert native(caller,world)==[11,11]
    for swap in ((False,) if args.role=="relr" else (False,True)):
        case=f"{mode}-{'swap' if swap else 'copy'}"
        src=world/case;src.write_bytes(create(caller,swap));src.chmod(0o755)
        result={"source":digest(src),"source_native":native(src,world),"source_role":runtime_role(src.read_bytes()),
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
                    rec.update(output=digest(out),native=native(out,world),role=runtime_role(out.read_bytes()))
                else: assert not out.exists()
                stream.append(rec)
            result["writers"][name]=stream
        assert digest(src)==result["source"]
        report["cases"][case]=result
(root/"native-relocation.json").write_text(json.dumps(report,indent=2)+"\n")
if args.require_preserved:
    for case, result in report["cases"].items():
        runs = result["writers"][args.require_preserved]
        if len(runs) != 3 or any(run["exit"] or run["native"] != result["source_native"] or
                                 run["role"]["rows"] != result["source_role"]["rows"] for run in runs):
            raise SystemExit(f"{case}: runtime relocation or native observation changed; see {root}/native-relocation.json")
