"""Read the allocation quantum, LOAD congruences and final protection from real first-path files."""
import gzip
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from build import HERE, ROOT
from controls import bindings, sha, version

PH = struct.Struct("<IIQQQQQQ")
SH = struct.Struct("<IIQQQQIIQQ")
DYN = struct.Struct("<QQ")
PAGES = [4096,8192,16384,32768,65536]
RELRO = 0x6474e552


def rows(b):
    ph,sh = struct.unpack_from("<QQ",b,32)
    pe,pn,se,sn = struct.unpack_from("<HHHH",b,54)
    assert pe==PH.size and se==SH.size and b[:6]==b"\x7fELF\x02\x01"
    return [(p,PH.unpack_from(b,p)) for p in range(ph,ph+pn*pe,pe)],[(p,SH.unpack_from(b,p)) for p in range(sh,sh+sn*se,se)]


def move_last_page(source,delta):
    """Retain the writable data and its original VA while changing its file origin."""
    b=bytearray(source)
    ps,ss=rows(b)
    off,p=[(off,p) for off,p in ps if p[0]==1][-1]
    assert p[2]<4096 and p[5]<p[6] and len(b)<=delta
    b+=bytes(delta-len(b))+source[:4096]
    struct.pack_into("<Q",b,off+8,p[2]+delta)
    struct.pack_into("<Q",b,off+48,4096)
    for base,s in ss:
        if s[2]&2 and p[3]<=s[3]<p[3]+p[6]:
            struct.pack_into("<Q",b,base+24,s[4]+delta)
    return b


def image(b):
    ps=[p for _,p in rows(b)[0]]
    loads=[p for p in ps if p[0]==1]
    dyn,=[p for p in ps if p[0]==2]
    relro,=[p for p in ps if p[0]==RELRO]
    fields={}
    for tag,val in DYN.iter_unpack(b[dyn[2]:dyn[2]+dyn[5]]):
        if tag==0: break
        fields[tag]=val
    pages={}
    for q in PAGES:
        if not all(p[2]%q==p[3]%q for p in loads): continue
        def owner(a):
            return [p for p in loads if p[6] and p[3]//q<=a//q<=(p[3]+p[6]-1)//q][-1]
        def read(a):
            p=owner(a)
            assert p[1]&4 and (p[5]==p[6] or a<p[3]+p[5])
            index=p[2]//q*q+(a-p[3]//q*q)
            return b[index]
        # Compare the actual mapping and the active file table at both ends.
        mapped=bytes(read(a) for a in range(dyn[3],dyn[3]+dyn[5]))
        assert mapped==b[dyn[2]:dyn[2]+dyn[5]]
        down=lambda n: n//q*q
        prot=(down(relro[3]),down(relro[3]+relro[6]))
        before=owner(dyn[3])[1]
        after=4 if prot[0]<=dyn[3]<prot[1] else before
        path=None
        tag=29 if 29 in fields else 15 if 15 in fields else None
        if tag:
            addr=fields[5]+fields[tag]
            chars=bytearray()
            for i in range(fields[10]-fields[tag]):
                byte=read(addr+i)
                if not byte: break
                chars.append(byte)
            else: raise ValueError("unterminated path")
            path=chars.decode()
        pages[q]={"relro":list(prot),"dynamic_load_flags":before,"after_relro":after,"stored_path":path}
    assert all(p[7] in (0,1) or p[7]&(p[7]-1)==0 and p[2]%p[7]==p[3]%p[7] for p in loads)
    return {"loads":[[p[2],p[3],p[5],p[6],p[7]] for p in loads],"dynamic":[dyn[2],dyn[3],dyn[5]],
            "relro":[relro[2],relro[3],relro[6]],"pages":pages}

def checked_image(f):
    result=image(f.read_bytes())
    report=subprocess.run(["readelf","-lW",f],capture_output=True,text=True,check=True)
    elected=[]
    for line in report.stdout.splitlines():
        fields=line.split()
        if fields and fields[0]=="LOAD":
            elected.append([int(fields[i],16) for i in [1,2,4,5,-1]])
    assert elected==result["loads"]
    return result


def compare(work,fixtures,upstream,preview):
    assert sha(preview)==json.loads((HERE/"factored.json").read_text())["editor_sha256"]
    package=work/"relocated"
    shutil.copytree(fixtures/"installed",package)
    bindir=package/"bin"
    bindir.mkdir()
    stock=fixtures/"vexe-lld"
    inputs={"official":stock,"private":fixtures/"zlib-first"}
    for distance in (12288,16384):
        modified=work/("copy-"+str(distance))
        modified.write_bytes(move_last_page(stock.read_bytes(),distance))
        modified.chmod(0o755)
        inputs[modified.name]=modified
    records={}
    for label,src in inputs.items():
        new = "$ORIGIN/../lib" if label=="private" else version["h"]["REQUEST"]
        orig=checked_image(src)
        env=dict(PATH=os.defpath,LC_ALL="C")
        before=subprocess.run([src],env=env|{"LD_LIBRARY_PATH":str(package/"lib")},check=True,capture_output=True).stdout.decode()
        assert before==("42 1.3.2 relocated package\n" if label=="private" else "42")
        outputs={}
        for which,cmd in (("d814",preview),("cpp",upstream)):
            for q in (None,4096,16384,65536):
                out=bindir/"edited"
                out.write_bytes(b"original destination")
                args=["--page-size",str(q)] if q else []
                p=subprocess.run([cmd,*args,"--set-rpath",new,"--output",out,src],env=env,capture_output=True)
                key=which+"-"+(str(q) if q else "omitted")
                if p.returncode:
                    assert which=="d814" and q in (4096,16384) and out.read_bytes()==b"original destination"
                    assert p.stderr==b"patchelf: no suitable startup DYNAMIC mapping\n"
                    outputs[key]={"refusal":p.stderr.decode().strip()}
                    continue
                out.chmod(0o755)
                assert subprocess.run([out],env=env,capture_output=True,check=True).stdout.decode()==before
                active=checked_image(out)
                assert all(x["stored_path"]==new for x in active["pages"].values())
                live=bindings["moved"].live(out,fixtures,src)
                assert live["writable"]==bool(active["pages"][os.sysconf("SC_PAGE_SIZE")]["after_relro"]&2)
                row={"file":sha(out),"image":active,"host_stdout":before,"host_dynamic_writable":live["writable"]}
                if which=="d814":
                    old_loads=orig["loads"]; new_loads=active["loads"]
                    assert len(old_loads)==len(new_loads)
                    a,b=next((a,b) for a,b in zip(old_loads,new_loads) if a!=b)
                    assert sum(a!=b for a,b in zip(old_loads,new_loads))==1
                    delta=(b[0]-a[0])-(b[1]-a[1])
                    assert delta==65536 and a[4]==b[4] and orig["pages"].keys()==active["pages"].keys()
                    for page,old in orig["pages"].items():
                        assert all(old[k]==active["pages"][page][k] for k in ("relro","dynamic_load_flags","after_relro"))
                    row["changed_load_file_minus_virtual_displacement"]=delta
                outputs[key]=row
        assert outputs["d814-omitted"]==outputs["d814-65536"]
        admitted={k for k in (4096,16384,65536) if k in orig["pages"]}
        assert admitted==({"copy-12288":{4096},"copy-16384":{4096,16384}}.get(label,{4096,16384,65536}))
        for k in (4096,16384,65536):
            assert (k in outputs[f"cpp-{k}"]["image"]["pages"])==(k in admitted)
        records[label]={"source":sha(src),"original":orig,"original_host_stdout":before,"requested":new,"results":outputs}
    return dict(preview=sha(preview),upstream=sha(upstream),host_page=os.sysconf("SC_PAGE_SIZE"),cases=records)

def fixtures(work,upstream):
    m,ins=bindings["moved"],bindings["installed"]
    work.mkdir()
    version["h"]["sources"](work)
    ins.installed(work,{"lean":m.LEAN,"upstream":upstream},m.OLD,m.REQUESTED,m.live,m.write)
    assert sha(work/"zlib-first")==json.loads((HERE/"bindings-factored.json").read_text())["package"]["candidate-runpath"]["source"]
    return work


if __name__=="__main__":
    upstream=Path(sys.argv[1]).resolve()
    preview=ROOT/"editor/.lake/build/bin/patchelf-lld-preview"
    with TemporaryDirectory(prefix="patchelf-enrolled-page-") as temp:
        work=Path(temp)
        inputs=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else fixtures(work/"inputs",upstream)
        result=compare(work,inputs,upstream,preview)
        sys.stdout.buffer.write(gzip.compress((json.dumps(result,indent=2)+"\n").encode(),mtime=0))
