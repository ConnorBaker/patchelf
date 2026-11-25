"""Run ordinary ADD and SET through the tagged preview on an LLD program and its renamed export."""
import json
from pathlib import Path
import re
import runpy
import shutil
import struct
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PUBLIC=HERE.parents[1]
prior=runpy.run_path(str(PUBLIC/"rename.py"))
h,run,sha=prior["h"],prior["run"],prior["sha"]
ROOT=prior["fixture"]["ROOT"]
SHA="d814a85538017647e37451cacb8589df45725baa8f814d1d05ec93db1c6650b3"
ORIGINAL="a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"


def split_pool(src,target):
    """Supply a separate byte-identical unallocated named pool, retaining the dynamic link."""
    data=bytearray(src.read_bytes())
    shoff,=struct.unpack_from("<Q",data,40)
    stride,count=struct.unpack_from("<HH",data,58)
    table=data[shoff:shoff+stride*count]
    rows=list(struct.iter_unpack("<II4QII2Q",table))
    idx,=[r[6] for r in rows if r[1]==6]
    clone=list(rows[idx])
    raw=data[clone[4]:clone[4]+clone[5]]
    struct.pack_into("<I",table,idx*stride,0)
    clone[2:5]=[0,0,len(data)]
    data.extend(raw)
    data.extend(bytes(-len(data)%8))
    struct.pack_into("<Q",data,40,len(data))
    struct.pack_into("<H",data,60,count+1)
    target.write_bytes(data+table+struct.pack("<II4QII2Q",*clone))
    target.chmod(0o755)


def check(w,exe):
    assert sha(exe)==SHA
    h["sources"](w)
    original=w/"vexe-lld"
    assert sha(original)==ORIGINAL
    run("cc","-Wall","-Werror","-shared","-fPIC",PUBLIC/"renamed.c","-ldl","-o",w/"renamed.so")
    bounded=(ROOT/"research/denotation/first-runpath/bounded.c").read_text()
    for role in ["RUNPATH","RPATH"]:
        source=w/(role+".c")
        source.write_text(bounded.replace("case DT_RUNPATH:","case DT_"+role+":"))
        run("cc","-Wall","-Werror","-shared","-fPIC",source,"-o",w/(role+".so"))
    portable="portable_package_api"
    (w/"names").write_text("exported_api "+portable+"\n")
    renamed=w/"renamed"
    shutil.copy2(original,renamed)
    run(exe,"--rename-dynamic-symbols","names",renamed.name,cwd=w)
    existing=w/"existing"
    shutil.copy2(original,existing)
    run(exe,"--set-rpath","/old",existing)
    split=w/"split"
    split_pool(original,split)
    subjects={"original":original,"renamed":renamed,"existing":existing,"split":split}
    cases,files=[],{}
    def invoke(label,flags,role,wanted,old,error=None,printed=False):
        app=w/"app"
        shutil.copy2(subjects[label],app)
        r=run(exe,*flags,app.name,cwd=w,check=False,env=h["FIXED"])
        assert r.returncode==(1 if error else 0) and r.stderr.decode()==(f"patchelf: {error}\n" if error else "")
        assert r.stdout.decode()==(old+"\n" if printed else "")
        digest=sha(app)
        if error: assert digest==sha(subjects[label])
        shown=run(exe,"--print-rpath",app).stdout.decode()
        assert shown==wanted+"\n"
        key=digest+"/"+role
        if key not in files:
            listing=run("readelf","-dW",app).stdout.decode()
            tags=re.findall(r"\((RPATH|RUNPATH)\).*?\[(.*)\]",listing)
            assert all(t==role and s==wanted for t,s in tags) and (not wanted or tags)
            env=h["FIXED"]|{"LD_PRELOAD":str(w/"renamed.so")+":"+str(w/(role+".so")),
                "RENAMED_EXPORT":portable,"ORIGINAL_DYNAMIC_ROOT":str(0x220940)}
            guest=run(app,env=env)
            answers=guest.stdout.decode().splitlines()
            assert answers==["exported_api@MYAPP_1.0="+("-1" if label=="renamed" else "42"),
                "exported_api@MYAPP_2.0=-1",portable+"@MYAPP_1.0="+("42" if label=="renamed" else "-1"),
                portable+"@MYAPP_2.0=-1","42"]
            fixed,=re.findall(r"bounded path \[(.*?)\]",guest.stderr.decode())
            _,_,_,sections=h["directory"](app.read_bytes())
            pool,=[row[3] for _,row in sections if row[1]==3 and row[2]&2]
            files[key]=dict(printed=shown,tags=tags,fixed=fixed,guest=answers,bytes=app.stat().st_size,pool_va=pool)
        cases.append(dict(source=label,argv=flags,exit=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode(),output=digest))
        return digest,files[key]
    for label in ["original","renamed","existing"]:
        first=label!="existing"
        for role in ["RUNPATH","RPATH"]:
            force=["--force-rpath"] if role=="RPATH" else []
            changes={}
            for op in ["set","add"]:
                value=h["REQUEST"] if first else "/new"
                expected=value if first or op=="set" else "/old:/new"
                outcomes=[]
                for size in [[],["--page-size","65536"]]:
                    args=force+size+["--"+op+"-rpath",value]
                    per_size=set()
                    for flagset in [args,["--print-rpath"]+args,args+["--print-rpath"]]:
                        out,obs=invoke(label,flagset,role,expected,"" if first else "/old",printed=flagset!=args)
                        assert obs["fixed"]==expected
                        per_size.add(out)
                    assert len(per_size)==1
                    outcomes.append(per_size.pop())
                if first: assert outcomes[0]==outcomes[1]
                changes[op]=outcomes
            assert (changes["set"]==changes["add"])==first
    for name,reason in [("set","no suitable startup DYNAMIC mapping"),("add","named path owners differ")]:
        invoke("split",["--print-rpath","--"+name+"-rpath",h["REQUEST"]],"RUNPATH","","",reason,True)
    for label,old in [("original",""),("existing","/old")]:
        for op in ["set","add"]:
            invoke(label,["--print-rpath","--"+op+"-rpath",""],"RUNPATH",old+":" if old and op=="add" else "",old,printed=True)
        for switches in [["--set-rpath","/ignored","--add-rpath","/new"],["--add-rpath","/new","--set-rpath","/ignored"]]:
            invoke(label,switches,"RUNPATH",old,old,"--set-rpath option not allowed with --add-rpath")
    return dict(source="22c7383239b521b2f0cdf249ddb52704761bcda5",binary=SHA,
                inputs={n:sha(f) for n,f in subjects.items()},files=files,cases=cases)


if __name__=="__main__":
    import gzip
    with TemporaryDirectory(prefix="patchelf-preview-paths-") as t:
        data=check(Path(t),(ROOT/"editor/.lake/build/bin/patchelf-lld-preview").resolve())
    Path(sys.argv[1]).write_bytes(gzip.compress((json.dumps(data,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
