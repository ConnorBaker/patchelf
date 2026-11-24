"""Observe first RUNPATH insertion through a moved, versioned private provider."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "lld-startup"))
from replay import FIXED, LEAN, REPO, SHA, REQUEST, directory, run, sha, versions

SONAME = "libpatchelf-prefix-choice.so.1"
REQUESTED = "$ORIGIN/../lib"
OLD = "$ORIGIN/../old"

def build(w):
    script = run("git", "-C", REPO, "show", SHA+":tests/verdef-relocate.sh").stdout.decode()
    for name, content in re.findall(r"""cat > "\$\{SCRATCH\}/([^"]+)" <<'EOF'\n(.*?)\nEOF""", script, re.S):
        (w/name).write_text(content+"\n")
    original = (w/"vexe.c").read_text()
    app = original.replace('printf("%d", exported_api());', 'printf("%d %d", exported_api(), package_flavor());')
    assert app != original
    (w/"app.c").write_text("extern int package_flavor(void);\n"+app)
    (w/"provider.c").write_text("int package_flavor(void) {return FLAVOR;}\n")
    for name, number, version in (("old",31,"1.0"),("lib",79,"1.0"),("incompatible",91,"2.0")):
        d = w/"libraries"/name
        d.mkdir(parents=True)
        (w/"provider.map").write_text("PREFIX_"+version+" {global: package_flavor; local: *;};\n")
        run("cc","-fuse-ld=lld","-shared","-fPIC","-DFLAVOR="+str(number),
            "-Wl,--version-script=provider.map","-Wl,-soname,"+SONAME, "provider.c","-o",d/SONAME,cwd=w)
    flags=["cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map"]
    (w/"libraries"/"unversioned").mkdir()
    run("cc","-fuse-ld=lld","-shared","-fPIC","-DFLAVOR=79","-Wl,-soname,"+SONAME,
        "provider.c","-o",w/"libraries"/"unversioned"/SONAME,cwd=w)
    for contract,lib in (("versioned","lib"),("unversioned","unversioned")):
        for label,extra in (("absent",[]),("existing",["-Wl,-rpath,"+OLD])):
            d=w/contract/label
            d.mkdir(parents=True)
            run(*flags,*extra,"app.c","-Llibraries/"+lib,"-l:"+SONAME,"-o","vexe-lld",cwd=w)
            (w/"vexe-lld").rename(d/"vexe-lld")
    scratch=w/"scratch/verdef-relocate"
    scratch.mkdir(parents=True)
    for f in ("vexe.c","vexe.map"):
        shutil.copyfile(w/f,scratch/f)
    run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic",
        "-Wl,--version-script=scratch/verdef-relocate/vexe.map","-o","scratch/verdef-relocate/vexe-lld",
        "scratch/verdef-relocate/vexe.c",cwd=w)
    (scratch/"vexe-lld").rename(w/"vexe")
    assert sha(w/"vexe")=="a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    for f in ("patchelf.cc","patchelf.h","elf.h"):
        (w/f).write_bytes(run("git","-C",REPO,"show",SHA+":src/"+f).stdout)
    run("c++","-std=c++17","-O1","patchelf.cc","-o","upstream",cwd=w)
    run("cc","-fPIC","-shared","-Wall","-Werror",HERE.parents[1]/"lld-startup/live.c","-o",w/"live.so","-ldl")
    return hashlib.sha256(script.encode()).hexdigest()

def live(exe,w,src):
    _,_,ps,_=directory(src.read_bytes())
    dyn,=(p for _,p in ps if p[0]==2)
    rows=list(struct.iter_unpack("<QQ",src.read_bytes()[dyn[2]:dyn[2]+dyn[5]]))
    debug,=(dyn[3]+16*i+8 for i,(t,_) in enumerate(rows) if t==21)
    init=dict(rows)[25]
    observed=run(exe,env=FIXED|{"LD_PRELOAD":str(w/"live.so"),"ORIGINAL_DEBUG_SLOT":str(debug),
                                "ORIGINAL_INIT_SLOT":str(init)})
    values={key:int(value) for key,value in re.findall(r"([a-z_]+)=(\d+)",observed.stderr.decode())}
    assert values["value"]==42 and values["live"] and observed.stdout==run(exe).stdout
    return values

def write(tool,src,dst,request,orig):
    result={}
    for printed in (False,True):
        dst.write_bytes(b"destination sentinel")
        proc=run(tool,*(["--print-rpath"] if printed else []),"--set-rpath",request,
                 "--output",dst,src,check=False)
        assert proc.stdout==((orig+"\n").encode() if printed else b"")
        trial={"status":proc.returncode,"diagnostic":proc.stderr.decode().strip()}
        if proc.returncode:
            assert dst.read_bytes()==b"destination sentinel"
        else:
            assert run(tool,"--print-rpath",dst).stdout==(request+"\n").encode()
            trial["file"]=sha(dst)
        if printed:
            assert trial==result
        result=trial
    return result

def verneed(source):
    data=source.read_bytes()
    _,_,_,sections=directory(data)
    section,=(s for _,s in sections if s[1]==0x6ffffffe)
    start=section[4]
    pos=start
    records=[]
    for i in range(section[7]):
        revision,count,_,aux,nxt=struct.unpack_from("<2H3I",data,pos)
        assert revision==1
        loc=pos+aux
        addresses=[]
        for j in range(count):
            assert start<=loc and loc+16<=start+section[5]
            _,_,_,_,delta=struct.unpack_from("<I2H2I",data,loc)
            addresses.append(loc-start)
            assert (delta==0)==(j+1==count)
            loc+=delta
        records.append({"header":pos-start,"auxiliary":addresses})
        assert (nxt==0)==(i+1==section[7])
        pos+=nxt
    return {"bytes":section[5],"records":records}

def package(w,tool,label,contract,variant):
    source=w/contract/variant/"vexe-lld"
    pack=w/(label+"-"+contract+"-"+variant)
    (pack/"bin").mkdir(parents=True)
    for sub in ("lib","old"):
        shutil.copytree(w/"libraries"/sub,pack/sub)
    original=pack/"bin"/"original"
    edited=pack/"bin"/"application"
    shutil.copy2(source,original)
    orig_path=OLD if variant=="existing" else ""
    assert run(tool,"--print-rpath",original).stdout==(orig_path+"\n").encode()
    assert run(original,env=FIXED|{"LD_LIBRARY_PATH":str(pack/"old")}).stdout==b"42 31"
    before=run(original,check=False)
    assert ((before.returncode,before.stdout)==(0,b"42 31") if orig_path else
            before.returncode==127 and SONAME.encode() in before.stderr)
    source_rows=run("readelf","-dW",source).stdout
    assert SONAME.encode() in source_rows and b"VERDEF" in source_rows and b"VERNEED" in source_rows
    assert (b"package_flavor@PREFIX_1.0" in run("readelf","-sDW",source).stdout) == (contract=="versioned")
    call=write(tool,original,edited,REQUESTED,orig_path)
    assert original.read_bytes()==source.read_bytes()
    result={"source":sha(source),"source_verdef":versions(source),"verneed":verneed(source),"initial_status":before.returncode,
            "initial_stdout":before.stdout.decode(),"edit":call}
    if not call["status"]:
        edited.chmod(0o755)
        result["final_verdef"]=versions(edited)
        assert run(edited).stdout==b"42 79"
        moved=w/(pack.name+"-moved")
        pack.rename(moved)
        exe=moved/"bin"/"application"
        result["process"]=live(exe,w,source)
        assert run(exe).stdout==b"42 79"
        trace=run(exe,env=FIXED|{"LD_TRACE_LOADED_OBJECTS":"1"}).stdout.decode()
        hit=re.search(re.escape(SONAME)+r" => ([^\s]+)",trace)
        provided=moved/"lib"/SONAME
        assert hit and Path(hit[1]).samefile(provided)
        result.update(provider="lib/"+SONAME,moved_stdout="42 79")
        provided.unlink()
        lost=run(exe,check=False)
        assert lost.returncode==127 and SONAME.encode() in lost.stderr
        result["withdrawn_status"]=lost.returncode
        shutil.copyfile(w/"libraries"/"incompatible"/SONAME,provided)
        wrong=run(exe,check=False)
        if contract=="versioned":
            assert wrong.returncode==1 and b"PREFIX_1.0" in wrong.stderr
        else:
            assert (wrong.returncode,wrong.stdout)==(0,b"42 91")
        result["wrong_version_status"]=wrong.returncode
    return result

def main(w,candidate):
    script=build(w)
    assert sha(LEAN)=="291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
    editors={"lean":LEAN,"upstream":w/"upstream"}
    if candidate:
        editors["candidate"]=candidate
    result={"upstream_source":SHA,"script_sha256":script,"request":REQUESTED,"subjects":{}}
    for label,tool in editors.items():
        src=w/"vexe"
        dst=w/"fixture.out"
        fixture=write(tool,src,dst,REQUEST,"")
        if not fixture["status"]:
            dst.chmod(0o755)
            assert run(dst).stdout==b"42"
            fixture["process"]=live(dst,w,src)
            fixture["version"]=versions(dst)
        cases={contract:{variant:package(w,tool,label,contract,variant)
                         for variant in ("absent","existing")} for contract in ("versioned","unversioned")}
        result["subjects"][label]={"sha256":sha(tool),"official_source_sha256":sha(src),"official_fixture":fixture,
                                   "packages":cases}
    from installed_zlib import installed
    result["installed_zlib"]=installed(w,editors,OLD,REQUESTED,live,write)
    observed={name:{contract:tuple(x["edit"]["status"] for x in views.values())
                    for contract,views in out["packages"].items()} for name,out in result["subjects"].items()}
    assert observed["lean"]=={"versioned":(1,1),"unversioned":(1,0)}
    assert observed["upstream"]=={"versioned":(0,0),"unversioned":(0,0)}
    assert result["subjects"]["lean"]["official_fixture"]["status"]==1
    assert result["subjects"]["upstream"]["official_fixture"]["status"]==0
    return result

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate",type=Path)
    parser.add_argument("--candidate-only",action="store_true",help="emit only the additional editor results")
    args=parser.parse_args()
    if args.candidate_only and not args.candidate:
        parser.error("--candidate-only requires --candidate")
    with tempfile.TemporaryDirectory(prefix="patchelf-lld-private-package-") as tmp:
        report=main(Path(tmp),args.candidate.resolve() if args.candidate else None)
        if args.candidate_only:
            report={"subject":report["subjects"]["candidate"],"zlib":report["installed_zlib"]["subjects"]["candidate"]}
        print(json.dumps(report,indent=2,sort_keys=True))
