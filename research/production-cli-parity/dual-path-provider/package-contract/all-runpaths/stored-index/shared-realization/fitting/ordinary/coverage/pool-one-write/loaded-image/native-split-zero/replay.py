"""Compare GNU-ld BSS execution, real object selection and ordinary path editing."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess as sp
import sys
import tempfile
import tarfile

HERE = Path(__file__).resolve().parent
EDITOR = "e723ae6fde2df65c01f859151ab1155215b98d8e2d99cda6cc013f151d8024ec"
REF = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
N = 1 << 21
ALIGN = 65536
INITIAL = "$ORIGIN/initial-private-lib"
REQUEST = "$ORIGIN/lib"
ENV = {"PATH":os.defpath,"LC_ALL":"C"}
PH = struct.Struct("<II6Q")


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def soname_arrays(image):
    dso=ctypes.CDLL(str(image),mode=os.RTLD_NOW|os.RTLD_LOCAL)
    arr=(ctypes.c_ubyte*N).in_dll(dso,"package_zero")
    getter=dso.package_get
    getter.argtypes=[ctypes.c_size_t]
    getter.restype=ctypes.c_uint
    bits=bytes(arr)
    samples=[getter(i) for i in (0,N//2-1,N//2,N-1)]
    return {"array_len":len(bits),"array_sha256":hashlib.sha256(bits).hexdigest(),"getter_samples":samples}


def linked_source(root):
    text=sp.check_output(["ld","-shared","--verbose"],text=True,env=ENV)
    parts=text.split("="*50)
    assert len(parts)==3 and parts[1].count("+ SIZEOF_HEADERS;")==1
    # GNU ld supplies the ordinary layout; reserve one PHDR-sized gap before the first section.
    script=root/"reserve.ld"
    script.write_text(parts[1].replace("+ SIZEOF_HEADERS;","+ SIZEOF_HEADERS + 56;"))
    sp.run(["cc","-O2","-fPIC","-c",HERE/"fixture.c","-o",root/"fixture.o"],check=True)
    linked=root/"linked.so"
    sp.run(["ld","-shared","--hash-style=both","--build-id=none","-z","now","-z","max-page-size=65536",
            "-soname","libpackage-zero.so","-rpath",INITIAL,"-T",script,"-o",linked,root/"fixture.o"],check=True)
    return linked, sha(script)


def sources(root, prebuilt):
    archive = HERE/"fixture-inputs.tar.gz"
    assert sha(archive)=="d29473074b97d086cdbfab367c5e0301bc29d34ef39e9f397dd550f3733c182e"
    with tarfile.open(archive,"r:gz") as tar:
        frozen={m.name:tar.extractfile(m).read() for m in tar.getmembers() if m.isfile()}
    if prebuilt:
        linked=root/"linked.so"
        linked.write_bytes(frozen["linked.so"])
        script_sha=None
    else:
        linked,script_sha=linked_source(root)
    wire=linked.read_bytes()
    off,=struct.unpack_from("<Q",wire,32)
    step,count=struct.unpack_from("<HH",wire,54)
    rows=[PH.unpack_from(wire,off+j*step) for j in range(count)]
    slot=off+step*count
    assert step==PH.size and wire[slot:slot+step]==bytes(step)
    sh,=struct.unpack_from("<Q",wire,40)
    shstep,shnum=struct.unpack_from("<HH",wire,58)
    for j in range(shnum):
        at=sh+j*shstep
        typ,=struct.unpack_from("<I",wire,at+4)
        beg,siz=struct.unpack_from("<QQ",wire,at+24)
        assert typ==8 or not siz or beg>=slot+step or beg+siz<=slot
    table=sp.check_output(["readelf","-Ws",linked],text=True,env=ENV)
    sym={int(m,16) for m in re.findall(r"^\s*\d+: ([\da-fA-F]+)\s+\S+ OBJECT\s+GLOBAL\s+DEFAULT\s+\d+ package_zero$",table,re.M)}
    address,=sym
    whole,=[r for r in rows if r[0]==1 and r[1]==6 and r[3]+r[5]<=address and address+N<=r[3]+r[6]]
    mid=address+N//2
    assert mid%ALIGN==0 and len(wire)<N and whole[3]<mid and whole[3]+whole[6]==address+N
    assert [r[3] for r in rows if r[0]==1]==sorted(r[3] for r in rows if r[0]==1)
    base=bytearray(wire)
    struct.pack_into("<H",base,56,count+1)
    spare=root/"spare.so";spare.write_bytes(base)
    variant=bytearray(base)
    PH.pack_into(variant,slot,1,6,0,mid,mid,0,address+N-mid,ALIGN)
    split=root/"split.so";split.write_bytes(variant)
    assert base[:slot]==variant[:slot] and base[slot+step:]==variant[slot+step:]
    changed=root/"file-prefix.so"
    fourth=bytearray(variant)
    struct.pack_into("<Q",fourth,slot+32,4)
    changed.write_bytes(fourth)
    assert fourth[:slot+32]==variant[:slot+32] and fourth[slot+40:]==variant[slot+40:]
    files=[linked,spare,split,changed]
    assert all(p.read_bytes()==frozen[p.name] for p in files)
    return files, {"slot":slot,"phdr_count_before":count,"address":address,"length":N,
              "mid":mid,"old_rw_phdr":whole,"later_rw_phdr":PH.unpack_from(variant,slot),
              "file_size":len(wire),"linker_script_sha256":script_sha}


def test(root,editor,upstream,sdk,lib,cells,prebuilt):
    if editor.suffix==".zst":
        tmp=root/"editor"
        with tmp.open("wb") as f: sp.run(["zstd","-dc",editor],stdout=f,check=True)
        tmp.chmod(0o700);editor=tmp
    assert sha(editor)==EDITOR and sha(upstream)==REF
    inputs,geo=sources(root,prebuilt)
    def run(args,env=None):
        p=sp.run(args,text=True,capture_output=True,env=env or ENV,timeout=30)
        return {"exit":p.returncode,"stdout":p.stdout.strip().replace(str(root),"<trial>"),
                "stderr":p.stderr.strip().replace(str(root),"<trial>")}
    cases={}
    def inspect(p,nonzero):
        guest=run(["/usr/bin/python3","-I","-S",__file__,"--guest",p])
        assert guest["exit"]==0, guest
        observed=json.loads(guest["stdout"])
        whole=bytearray(N)
        if nonzero:
            whole[N//2:N//2+4]=b"\x7fELF"
        assert observed["array_sha256"]==hashlib.sha256(whole).hexdigest()
        assert observed["getter_samples"]==([0,0,127,0] if nonzero else [0]*4)
        a=run([editor,"validate",p])
        assert a["exit"]==0, a
        out={"sha":sha(p),"guest":guest,"validate":a}
        if sdk:
            env={**ENV,"PATH":str(sdk)+":"+ENV["PATH"],"LEAN_PATH":str(lib)}
            out["object_readers"]=run([sdk/"lean","--run",HERE/"Probe.lean",p,str(geo["address"]),str(N)],env)
            if cells:
                env["LEAN_PATH"]=str(cells)+":"+str(lib)
                out["zero_cells"]=run([sdk/"lean","--run",HERE/"ProbeCells.lean",p,str(geo["address"]),str(N)],env)
            for key in ("object_readers","zero_cells") if cells else ("object_readers",):
                assert out[key]["exit"]==0 and not out[key]["stderr"], out[key]
        return out
    for image in inputs:
        label=image.stem
        nonzero=label=="file-prefix"
        cases[label]=inspect(image,nonzero)
        for tag,tool in [("selected",editor),("upstream",upstream)]:
            out=root/f"{label}-{tag}.so"; out.write_bytes(b"old destination")
            cmd=run([tool,"--force-rpath","--set-rpath",REQUEST,"--output",out,image])
            case={"command":cmd}
            if cmd["exit"]==0:
                case.update(inspect(out,nonzero))
                tags=sp.check_output(["readelf","-Wd",out],env=ENV,text=True)
                assert re.findall(r"\((RPATH|RUNPATH)\).*?\[(.*?)\]",tags)==[("RPATH",REQUEST)]
            else: assert out.read_bytes()==b"old destination"
            cases[f"{label}-{tag}"]=case
    for label in ("linked","spare","split","file-prefix"):
        failing=label in ("split","file-prefix")
        for tag in ("selected","upstream"):
            passed=not (failing and tag=="selected")
            cmd=cases[label+"-"+tag]["command"]
            assert (cmd["exit"]==0)==passed,(label,cmd)
            if not passed: assert cmd["stderr"]=="patchelf: unsupported i386 runtime extent"
        if sdk:
            lines=cases[label]["object_readers"]["stdout"].splitlines()
            assert len(lines)==11 and all(("error:" in line)==failing for line in lines)
            if cells:
                lines=cases[label]["zero_cells"]["stdout"].splitlines()
                assert len(lines)==10 and all(("uniform=false" in line)==(label=="file-prefix") for line in lines)
                assert all(("payload error:" in line)==(label=="file-prefix") for line in lines)
    bindings = None
    if sdk:
        bindings = {"sdk":sp.check_output([sdk/"lean","--version"],text=True).strip(),
                    "mapped_source":sha(lib/"Patchelf/Elf/MappedPathSet.lean"),
                    "objects_source":sha(lib/"Patchelf/Elf/ClassObjects.lean"),
                    "role_source":sha(lib/"Patchelf/Elf/PathSymbolNames.lean")}
        if cells:
            bindings.update({"cells_source":sha(cells/"ZeroCells.lean"),"cells_interface":sha(cells/"ZeroCells.olean")})
    return {"reader_bindings":bindings,"native":EDITOR,"upstream":REF,"request":REQUEST,"old_path":INITIAL,"geometry":geo,
            "compiler":None if prebuilt else sp.check_output(["cc","--version"],text=True).splitlines()[0],
            "linker":None if prebuilt else sp.check_output(["ld","--version"],text=True).splitlines()[0],"page":os.sysconf("SC_PAGE_SIZE"),"cases":cases}


if __name__=="__main__":
    if len(sys.argv)==3 and sys.argv[1]=="--guest":
        print(json.dumps(soname_arrays(Path(sys.argv[2]))))
    else:
        p=argparse.ArgumentParser(description=__doc__)
        p.add_argument("--native",required=True,type=Path)
        p.add_argument("--upstream",required=True,type=Path)
        p.add_argument("--sdk",type=Path)
        p.add_argument("--lib",type=Path)
        p.add_argument("--cells",type=Path,help="optional verified ZeroCells module prefix")
        p.add_argument("--from-archive",action="store_true",help="reuse the exact GNU-ld source before constructing the variants")
        p.add_argument("--report",type=Path)
        args=p.parse_args()
        assert bool(args.sdk)==bool(args.lib)
        with tempfile.TemporaryDirectory(prefix="zero-lib-") as tmp:
            result=test(Path(tmp),args.native.resolve(),args.upstream.resolve(),args.sdk,args.lib,args.cells,args.from_archive)
        if args.report: args.report.write_text(json.dumps(result,indent=2)+"\n")
        for k,v in result["cases"].items():
            print(k, "edit",v.get("command",{}).get("exit"),"guest",v.get("guest",{}).get("exit"),
                  "validate",v.get("validate",{}).get("exit"),v.get("object_readers",{}).get("stdout","").splitlines()[-1:])
