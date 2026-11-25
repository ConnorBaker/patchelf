"""Compare original-file offers with the public edits, glibc and the real callback traces."""
import argparse, hashlib, json, os, re, runpy, shutil, struct, sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
RET=HERE.parents[1]
sibling=RET/"version-meaning/replacement"
sys.path.insert(0,str(sibling))
v=runpy.run_path(str(sibling/"replay.py"))
h,ROOT,run,sha,joint=(v[k] for k in ["h","ROOT","run","sha","JOINT"])
cb=runpy.run_path(str(joint/"callbacks/check.py"))
pred=RET/"version-meaning/publication/page-domain/Predict.lean"

def library(native):
    e=native.parents[3]
    names=[e/"proofs/.lake/build/lib/lean",e/".lake/build/lib/lean",e/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]
    return os.environ | {"PATH":str(h["SDK"])+":"+os.environ["PATH"],"LEAN_PATH":os.pathsep.join(map(str,names))}

def protection(f, addresses):
    _,_,ps,_=h["directory"](f.read_bytes())
    result={}
    for q in [4096,8192,16384,32768,65536]:
        for role,addr in addresses.items():
            slots=[p for _,p in ps if p[0]==1 and p[6] and p[3]//q*q<=addr<(p[3]+p[6]+q-1)//q*q]
            assert slots,(q,role,addr)
            flags=slots[-1][1]
            relro=any(p[0]==0x6474e552 and p[3]//q*q<=addr<(p[3]+p[6])//q*q for _,p in ps)
            result.setdefault(role,[]).append(flags & ~2 if relro else flags)
    return result


def info(f):
    b=f.read_bytes(); tags,_,debug,_,_,mapped=h["image"](b)
    phoff,_,ps,ss=h["directory"](b)
    names=ss[struct.unpack_from("<H",b,62)[0]][1]
    sections={}
    for _,s in ss:
        p=names[4]+s[0]; n=b[p:b.index(b"\0",p)].decode()
        if n in [".plt",".gnu.version_d",".dynstr",".dynamic",".fini_array"]:
            raw=b[s[4]:s[4]+s[5]]
            assert mapped(s[3],s[5])==raw and s[3]%max(1,s[8])==0
            sections[n]=[s[3],s[4],s[5],hashlib.sha256(raw).hexdigest()]
    assert sections[".gnu.version_d"][0]==tags[0x6ffffffc] and sections[".dynstr"][0]==tags[5]
    assert sections[".fini_array"][0]==tags[26] and sections[".fini_array"][2]==tags[28]
    return {"sha256":sha(f),"bytes":len(b),"phoff":phoff,"phnum":len(ps),"sections":sections,
            "array":[v for v, in struct.iter_unpack("<Q",mapped(tags[26],tags[28]))],
            "debug":debug,"init":tags[25],"fini":tags.get(13),"tags":[k for k in [15,29] if k in tags]}

def check(w,base,always,direct,guard):
    h["sources"](w)
    for f in [joint.parent/"bounded.c",v["v"]["prior"]/"version-package/version-reader.c",RET/"lld/old-debug.c"]:
        run("cc","-shared","-fPIC",f,"-ldl","-o",w/(f.stem+".so"))
    src=w/"vexe-lld"; old=info(src); srcview=v["view"](src)
    assert sha(src)=="a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    fixed={"plt":old["sections"][".plt"][0],"fini_array":old["sections"][".fini_array"][0],"init_array":old["init"],
           "dynamic":old["sections"][".dynamic"][0],"debugger":old["debug"]}
    flags=protection(src,fixed)
    editors={"prior":base,"always":always,"unified":direct,"guarded":guard}
    data={"original":old,"editors":{n:sha(e) for n,e in editors.items()},"cases":{},"callbacks":{}}
    data["original_permissions"]=flags
    read=[src];dirs={}
    for name in ["unified","guarded"]:
        d=w/("qualify-"+name);d.mkdir();dirs[name]=d
    for n in [205,2098,2099,8192]:
        path="$ORIGIN/"+"r"*(n-8)
        for force in [False,True]:
            act=("rpath" if force else "runpath")+str(n)
            cases={}
            for name,exe in editors.items():
                f=w/(name+"-"+act);shutil.copy2(src,f)
                q=run(exe,"--print-rpath",*(["--force-rpath"] if force else []),"--set-rpath",path,f,check=False)
                assert q.stdout==b"\n" and (q.returncode==0)==(name!="prior" or n<=2098)
                if q.returncode:
                    assert sha(f)==sha(src);cases[name]={"unchanged":True,"stderr":q.stderr.decode().strip()};continue
                new=info(f);read.append(f)
                assert protection(f,fixed)==flags
                new["allocated_permissions"]=protection(f,{"dynstr":new["sections"][".dynstr"][0],"version":new["sections"][".gnu.version_d"][0]})
                assert new["sections"][".plt"]==old["sections"][".plt"]
                assert new["sections"][".gnu.version_d"][3]==old["sections"][".gnu.version_d"][3]
                assert new["array"]==[old["fini"],*old["array"]] and new["debug"]==old["debug"]
                assert new["sections"][".fini_array"][0]+8==old["sections"][".fini_array"][0]
                assert run(exe,"--print-rpath",f).stdout==path.encode()+b"\n" and new["tags"]==[15 if force else 29]
                live=v["consume"](f,srcview,w,True,False)
                bound=live.pop("compiled_runpath")
                assert bound==("<absent>" if force else path) and live["same_debug"]==1 and live["writable"]==0
                e=h["FIXED"] | {"LD_PRELOAD":str(w/"arrays.so"),"ORIGINAL_INIT_SLOT":str(old["init"]),
                    "ORIGINAL_FINI_SLOT":str(old["sections"][".fini_array"][0])}
                nums={k:int(n) for k,n in re.findall(r"([a-z_]+)=(\d+)",run(f,env=e).stderr.decode())}
                assert nums["active_init"]==nums["fixed_init"] and nums["fixed_fini"]==old["array"][0] and nums["active_fini"]==old["fini"]
                cases[name]={"file":new,"run":live | nums | {"compiled_runpath_size":None if force else len(bound)}}
                if name in dirs:
                    d=dirs[name]/act;d.mkdir()
                    (d/"input").write_bytes(src.read_bytes());(d/"path").write_text(path)
                    if force:(d/"force").touch()
            assert cases["guarded"]==cases["unified"]
            if n<=2098:assert cases["prior"]==cases["unified"]
            data["cases"][act]=cases
    run(h["SDK"]/"lean","-DwarningAsError=true","--run",HERE/"Views.lean",*read,env=library(guard))
    data["mapped_files"]=len(read)
    for name,graph in dirs.items():
        run(h["SDK"]/"lean","-DwarningAsError=true",pred,env=library(editors[name]) | {"CASES":str(graph)})
        for d in graph.iterdir():
            f=w/(name+"-"+d.name);offer=d/"offer"
            assert (d/"readers").read_text()=="true true true" and not (d/"refusal").exists() and sha(f)==sha(offer)
            data["cases"][d.name][name]["offer"]=sha(offer)
    for prio,trace in [(202,b"BHML"),(404,b"BMHL")]:
        d=w/str(prio);d.mkdir();app=cb["build"](d,prio)
        assert run(app).stdout==trace
        for label,native in [("prior",base),("unified",direct),("guarded",guard)]:
            f=d/label;shutil.copy2(app,f)
            q=run(native,"--set-rpath","$ORIGIN/"+"r"*(8192-8),f,check=False)
            assert (q.returncode==0)==(label!="prior") and run(f).stdout==trace
            data["callbacks"][str(prio)+"/"+label]={"src":sha(app),"out":sha(f),"status":q.returncode,"before_after":trace.decode()}
    return data

if __name__=="__main__":
    with TemporaryDirectory(prefix="patchelf-split-readers-") as tmp:
        print(json.dumps(check(Path(tmp),*(Path(p).resolve() for p in sys.argv[1:])),indent=2))
