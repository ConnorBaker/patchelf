"""Case 61 with a real Nix reference, compiled ELF client and disk-backed glibc mappings."""
import argparse
import ctypes as c
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p/".git").exists())
TEST = REPO / "lean/tests/cases/61-cli-program-roles.sh"
REBACK = HERE.parents[2] / "original-load-tail/installed-unload/prewrite/combined-49b/suite/strict-alternatives/case61-reback/realize.py"
operations = runpy.run_path(str(REBACK))
image = operations["image"]
Elf = operations["roles"](TEST)
SCANNER = "059d1ed350b1cbd9ac494d9528ad6c9be05c223a1f1b1f73fdf6a3430f6a338e"
UPSTREAM = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
store='/nix/store/wqgd8pbgnxrvjqhrywaqfvm0n4l08kp7-nix-pgo-2.36.0pre20261113_602cd88-with-tarmac'
old=store+'/lib'; literal=old.encode()+bytes(1)
key=Path(store).name[:32].encode()
code=r'''
int answer(void){return 47;}
__asm__(".text\n.global read_hash\n.type read_hash,%function\n.hidden watched\n"
        "read_hash:\n adr x1, watched\n ldrb w0, [x1,w0,uxtw]\n ret\n.size read_hash,.-read_hash\n");
'''

def make(work, watch_address, split=False, provider=store):
    old = str(provider)+"/lib"
    literal = old.encode()+bytes(1)
    key = Path(provider).name[:32].encode()
    linked = work / "linked.so"
    subprocess.run(["cc", "-shared", "-fPIC", "-nostdlib", "-Wl,--build-id=none",
                    "-Wl,-rpath,"+old, "-Wl,--defsym=watched="+str(watch_address),
                    "-x", "c", "-", "-o", linked], input=code, text=True, check=True)
    data = bytearray(linked.read_bytes())
    elf = Elf(data)
    pool_index, pool = elf.sh[b".dynstr"]
    _, dynamic = elf.sh[b".dynamic"]
    load_index = max((i for i,p in enumerate(elf.ph) if p[0]==1), key=lambda i: elf.ph[i][3])
    load = elf.ph[load_index]
    assert load[5] == load[6]
    offset = (len(data)+7)//8*8
    if split:
        hash_index = data.index(key,pool[4],pool[4]+pool[5]) - pool[4]
        offset += (4080 - (load[3]+offset-load[2]+hash_index))%4096
    data.extend(bytes(offset-len(data)) + data[pool[4]:pool[4]+pool[5]])
    address = load[3]+offset-load[2]
    struct.pack_into("<QQ", data, elf.so+64*pool_index+16, address, offset)
    row = next(i for i in range(dynamic[4], dynamic[4]+dynamic[5], 16)
               if struct.unpack_from("<Q", data, i)[0]==5)
    struct.pack_into("<Q",data,row+8,address)
    for i in [load_index,elf.which(2)]:
        length = len(data)-elf.ph[i][2] + (512 if i==load_index else 0)
        struct.pack_into("<QQ",data,elf.po+i*56+32,length,length)
    data.extend(bytes(512))
    dormant = data.index(literal, pool[4], pool[4]+pool[5])
    data[dormant:dormant+len(literal)] = bytes(len(literal))
    return bytes(data),offset,pool[5],address+data.index(key,offset)-offset


def split_file(raw, watch):
    data = bytearray(raw)
    elf = Elf(data)
    writable, load = next((i,p) for i,p in enumerate(elf.ph) if p[0]==1 and p[1]==6)
    cut = (watch//4096+1)*4096
    first_size = cut-load[3]
    old_offset = load[2]+first_size
    remaining = load[5]-first_size
    assert 0<first_size<load[5] and old_offset%4096==0 and watch%4096==4080
    assert load[5]==load[6] and old_offset+remaining==len(raw)
    new_offset = old_offset+((len(raw)-old_offset+65535)//65536)*65536
    data.extend(bytes(new_offset-len(data)))
    data.extend(raw[old_offset:old_offset+remaining])
    data[old_offset:old_offset+remaining] = bytes(remaining)

    # Reuse vacant bytes following RX data for the enlarged program table.
    rows = [list(p) for p in elf.ph]
    rx, = [i for i,p in enumerate(rows) if p[:2]==[1,5]]
    table = rows[rx][2]+rows[rx][5]
    count = len(rows)+1
    assert table%8==0 and not any(data[table:table+count*56]) and table+count*56<=4096
    rows[rx][5] += count*56
    rows[rx][6] += count*56
    rows[writable][5] = rows[writable][6] = first_size
    rows.append([1,6,new_offset,cut,cut,remaining,remaining,4096])
    struct.pack_into("<Q",data,32,table)
    struct.pack_into("<H",data,56,count)
    for i,p in enumerate(rows):
        struct.pack_into("<II6Q",data,table+i*56,*p)
    for i,section in elf.sh.values():
        if section[4]>=old_offset and section[2]&2:
            struct.pack_into("<Q",data,elf.so+i*64+24,new_offset+section[4]-old_offset)
    return bytes(data)


def host_read(path, va, tail, size):
    class Map(c.Structure):
        _fields_ = [("base",c.c_size_t),("name",c.c_char_p),("dyn",c.c_size_t)]
    so = c.CDLL(str(path))
    ptr = c.POINTER(Map)()
    info = c.CDLL(None).dlinfo
    info.argtypes=[c.c_void_p,c.c_int,c.c_void_p]
    assert info(so._handle,2,c.byref(ptr)) == 0
    base = ptr.contents.base
    rows={}
    for j in range(256):
        k,v=struct.unpack("QQ",c.string_at(ptr.contents.dyn+j*16,16))
        if k==0:break
        rows[k]=v
    else:raise AssertionError("missing DT_NULL")
    pool=rows[5] if rows[5]>=base else base+rows[5]
    rpath = c.string_at(pool+rows[29]).decode()
    so.read_hash.argtypes=[c.c_uint]
    values=bytes(so.read_hash(i) for i in range(32))
    assert so.answer()==47 and values==c.string_at(base+va,32)
    segments=[]
    file=path.read_bytes()
    for line in Path("/proc/self/maps").read_text().splitlines():
        cols=line.split(None,5)
        lo,hi=(int(x,16) for x in cols[0].split("-"))
        a,b=max(lo,base+va),min(hi,base+va+32)
        if a>=b:continue
        assert len(cols)==6 and Path(cols[5]).samefile(path) and cols[1][0]=="r"
        pos=int(cols[2],16)+a-lo
        assert values[a-(base+va):b-(base+va)]==file[pos:pos+b-a]
        segments.append({"va":a-base,"offset":pos,"width":b-a,"permissions":cols[1]})
    assert sum(r["width"] for r in segments)==32
    return {"path":rpath,"answer":47,"nativeBytes":values.hex(),"mappings":segments,
            "sourcePostNull":{"va":tail,"size":size,"sha256":hashlib.sha256(c.string_at(base+tail,size)).hexdigest()}}


def collect(work, scanner, upstream):
    digest=lambda b:hashlib.sha256(b).hexdigest()
    assert os.uname().machine=="aarch64" and os.sysconf("SC_PAGE_SIZE")==4096
    assert digest(scanner.read_bytes())==SCANNER and digest(upstream.read_bytes())==UPSTREAM
    registered=subprocess.check_output(["nix-store","--query","--hash",store],text=True).strip()
    results={}
    tails={}
    def measure(label,data,va,off,length):
        p=work/label
        p.write_bytes(data)
        tail,size,source_digest=tails[va]
        native=json.loads(subprocess.check_output([sys.executable,__file__,"--observe",p,str(va),str(tail),str(size)]))
        native["sourcePostNull"]["originalSha256"]=source_digest
        planned = subprocess.check_output(["readelf","-dW",p],text=True)
        assert re.search(r"\(RUNPATH\).*?\["+re.escape(native["path"])+r"\]",planned)
        inst=subprocess.check_output(["objdump","-d","--disassemble=read_hash",p],text=True)
        assert re.search(rf"adr\s+x1, {va:x}\b",inst) and re.search(r"ldrb\s+w0, \[x1, w0, uxtw\]",inst)
        nar=subprocess.check_output(["nix-store","--dump",str(p)])
        scan=subprocess.check_output([scanner,p,Path(store).name],text=True).splitlines()
        at=[i for i in range(len(data)) if data.startswith(key,i)]
        assert nar.count(key)==len(at) and scan==([Path(store).name] if at else [])
        e=Elf(data);_,pool=e.sh[b'.dynstr']
        opaque=next((r for r in e.ph if r[0]==0x6fffffb0),None)
        if opaque: assert e.payload(0x6fffffb0)==literal
        results[label] = {"sha":digest(data),"sourcePool":[off,length],"activePool":[pool[4],pool[5]],
          "literalInSourcePool":literal in data[off:off+length],
          "literalInActivePool":literal in data[pool[4]:pool[4]+pool[5]],
          "rawHashOffsets":at,"narHashCount":nar.count(key),"nixReferenceSet":scan,"host":native,
          "opaqueFileOffset":None if opaque is None else opaque[2]}
    for split in [False,True]:
        _,_,_,wanted=make(work,0,split)
        src,off,width,va=make(work,wanted,split)
        assert wanted==va and src.count(key)==1 and (va//4096!=(va+31)//4096)==split
        model=Elf(src)
        dynamic=model.ph[model.which(2)]
        first=next(i+16 for i in range(0,dynamic[5]-15,16) if struct.unpack_from("<Q",src,dynamic[2]+i)[0]==0)
        tails[va]=(dynamic[3]+first,dynamic[5]-first,digest(src[dynamic[2]+first:dynamic[2]+dynamic[5]]))
        prefix="cross-" if split else "one-"
        measure(prefix+"source",src,va,off,width)
        _,target=image(src,TEST,old_spelling=literal)
        measure(prefix+"rebacked",target,va,off,width)
        if split:
            measure("cross-split",split_file(target,va),va,off,width)
            continue
        inp=work/"one-source";edit=work/"ordinary"
        subprocess.run([upstream,"--set-rpath","/x","--output",edit,inp],check=True)
        measure("one-upstream",edit.read_bytes(),va,off,width)
        for mode, keep in [("fixed",True),("moved",False)]:
            shared,out=image(src,TEST,mode,keep,old_spelling=literal)
            measure("one-alias-original",shared,va,off,width)
            measure("one-alias-"+mode,out,va,off,width)
        assert target.count(key)==1
        copy=bytearray(target);copy[copy.index(key)]^=1
        measure("one-changed",bytes(copy),va,off,width)
        measure("one-trailer",bytes(copy)+key,va,off,width)
    watch={"one-source":(1,1),"one-rebacked":(1,1),"one-upstream":(0,0),"one-alias-original":(1,1),
           "one-alias-fixed":(2,1),"one-alias-moved":(1,1),"one-changed":(0,0),"one-trailer":(1,0),
           "cross-source":(1,1),"cross-rebacked":(1,1),"cross-split":(0,1)}
    for label,(n,match) in watch.items():
        r=results[label];ns=r["host"]; assert r["narHashCount"]==n and (ns["nativeBytes"]==key.hex())==bool(match)
        prior=label in {"one-source","one-alias-original","cross-source"}
        assert ns["path"]==(old if prior else "/x")
        suffix=ns["sourcePostNull"]
        assert (suffix["originalSha256"]==suffix["sha256"])==bool(match)
        assert r["literalInActivePool"]==prior
        assert r["literalInSourcePool"]==(prior or label=="one-alias-fixed")
        assert len(ns["mappings"])==(2 if label=="cross-split" else 1)
    return {"registeredStore":store,"registeredNarHash":registered,
            "scanner":SCANNER,"upstream":UPSTREAM,"generator":{"gcc":subprocess.check_output(["cc","--version"],text=True).splitlines()[0],
            "page":4096,"case61":digest(TEST.read_bytes()),"rebackRecipe":digest(REBACK.read_bytes())},
            "cases":results}


if __name__=="__main__":
    if sys.argv[1:2]==["--observe"]:
        print(json.dumps(host_read(Path(sys.argv[2]),*map(int,sys.argv[3:]))))
    else:
        p=argparse.ArgumentParser(description=__doc__)
        for arg in ["scanner","upstream"]:p.add_argument(arg,type=lambda s:Path(s).resolve())
        args=p.parse_args()
        with tempfile.TemporaryDirectory(prefix="case61-nar-") as work:
            print(json.dumps(collect(Path(work),args.scanner,args.upstream),indent=2))
