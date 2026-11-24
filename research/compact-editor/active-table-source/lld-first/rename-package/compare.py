"""Check rename and RUNPATH composition on an installed LLD versioned package."""
import argparse
import json
from pathlib import Path
import shutil
import struct
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"package"))
from moved import FIXED, LEAN, OLD, REPO, REQUESTED, SONAME, build, directory, live, run, sha

NEW="libpatchelf-prefix-switch.so.1"
RENAME=["--replace-needed",SONAME,NEW]
SET=["--set-rpath",REQUESTED]
PRINT=["--print-rpath","--print-needed"]
REF="0387d0b558d7cbe801139e43447b1f805d505750f35d6a527e297d84cffe6c0d"
OCC="d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"

def needs(exe):
    data=exe.read_bytes()
    _,_,programs,sections=directory(data)
    ph,=(p for _,p in programs if p[0]==2)
    rows=list(struct.iter_unpack("<2Q",data[ph[2]:ph[2]+ph[5]]))
    rows=rows[:next(i for i,k in enumerate(rows) if k[0]==0)]
    def mapped(va):
        pos,=(p[2]+va-p[3] for _,p in programs if p[0]==1 and p[3]<=va<p[3]+p[5])
        return pos
    def string(base,idx):
        return data[base+idx:data.index(0,base+idx)].decode()
    def chain(pos,count,pool):
        result=[]
        for i in range(count):
            rev,n,idx,aux,nxt=struct.unpack_from("<2H3I",data,pos)
            assert rev==1 and n>0
            a=pos+aux
            names=[]
            for j in range(n):
                _,_,_,name,step=struct.unpack_from("<I2H2I",data,a)
                names.append(string(pool,name))
                assert (step==0)==(j+1==n)
                a+=step
            result.append([string(pool,idx),names])
            assert (nxt==0)==(i+1==count)
            pos+=nxt
        return result
    d=dict(rows)
    strings=mapped(d[5])
    runtime=chain(mapped(d[0x6ffffffe]),d[0x6fffffff],strings)
    shstr=sections[struct.unpack_from("<H",data,62)[0]][1][4]
    section,=(s for _,s in sections if s[1]==0x6ffffffe and string(shstr,s[0])==".gnu.version_r")
    linked_pool=sections[section[6]][1]
    assert string(shstr,linked_pool[0])==".dynstr"
    linked=chain(section[4],section[7],linked_pool[4])
    assert linked==runtime
    needed=[string(strings,i) for t,i in rows if t==1]
    external=run("readelf","--version-info","--wide",exe).stdout.decode()
    assert all("File: "+file in external and all("Name: "+n in external for n in versions) for file,versions in linked)
    return {"needed":needed,"vn_file_and_versions":linked,"path_va":d[5]+(d[29] if 29 in d else d[15]) if 29 in d or 15 in d else None}

def readings(file,tool):
    obs=needs(file)
    assert run(tool,"--print-needed",file).stdout.decode().splitlines()==obs["needed"]
    obs["runpath"]=run(tool,"--print-rpath",file).stdout.decode().rstrip("\n")
    return obs

def step(src,dst,tool,args):
    before=readings(src,tool)
    outputs={}
    for flags in ([],PRINT[:1],PRINT[1:],PRINT):
        dst.write_bytes(b"private destination")
        proc=run(tool,*flags,*args,"--output",dst,src,check=False)
        printed=proc.stdout.decode().splitlines()
        outputs[" ".join(flags) or "quiet"]=printed
        if not flags:
            assert not printed
            result={"status":proc.returncode,"diagnostic":proc.stderr.decode().strip()}
            expected=dst.read_bytes()
        assert proc.returncode==result["status"] and proc.stderr.decode().strip()==result["diagnostic"]
        assert dst.read_bytes()==expected
        if proc.returncode==0:
            assert printed==([before["runpath"]] if "--print-rpath" in flags else [])+(
                before["needed"] if "--print-needed" in flags else [])
        else:
            assert expected==b"private destination"
    # The in-place run uses a different file from both source and explicit destination.
    inplace=dst.with_name("in-place")
    shutil.copy2(src,inplace)
    p=run(tool,*PRINT,*args,inplace,check=False)
    assert p.returncode==result["status"] and p.stderr.decode().strip()==result["diagnostic"]
    assert p.stdout.decode().splitlines()==outputs[" ".join(PRINT)]
    assert inplace.read_bytes()==(src.read_bytes() if p.returncode else expected)
    result["stdout"]=outputs
    if not result["status"]:
        dst.chmod(0o755)
        result.update(file=sha(dst),readings=readings(dst,tool))
    return result

def prepare(w):
    script=build(w)
    run("cc","-fPIC","-shared","-Wall","-Werror",HERE/"fixed-path.c","-o",w/"fixed-path.so")
    (w/"lib-ver.map").write_text("PREFIX_1.0 {global: package_flavor; local: *;};\n")
    run("cc","-fuse-ld=lld","-shared","-fPIC","-DFLAVOR=79","-Wl,--version-script=lib-ver.map",
        "-Wl,-soname,"+NEW,"provider.c","-o",NEW,cwd=w)
    return script

def fixed_paths(w,exe,source_va,expected):
    result=run(exe,env=FIXED|{"LD_PRELOAD":str(w/"fixed-path.so"),"ORIGINAL_PATH_VA":str(source_va),
                              "PATH_READ_WIDTH":str(len(OLD)+1)})
    values=dict(x.split() for x in result.stderr.decode().splitlines())
    assert values["active"]==(expected+"\0").encode().hex()
    return values

def case(w,name,tool,order,stages):
    prefix=w/(name+"-"+order)
    for sub in ("bin","lib","old"):
        (prefix/sub).mkdir(parents=True,exist_ok=True)
    original=prefix/"bin"/"original"
    shutil.copy2(w/"versioned"/"existing"/"vexe-lld",original)
    shutil.copy2(w/"libraries"/"old"/SONAME,prefix/"old"/SONAME)
    shutil.copy2(w/NEW,prefix/"lib"/NEW)
    assert run(original).stdout==b"42 31"
    src=original
    reports=[]
    original_obs=readings(original,tool)
    assert original_obs["runpath"]==OLD and [SONAME,["PREFIX_1.0"]] in original_obs["vn_file_and_versions"]
    old_fixed=fixed_paths(w,original,original_obs["path_va"],OLD)
    assert old_fixed["original"]==old_fixed["active"]
    original_digest=sha(original)
    for i,argv in enumerate(stages):
        dst=prefix/"bin"/("after"+str(i))
        report=step(src,dst,tool,argv)
        reports.append(report)
        if report["status"]:
            assert sha(original)==original_digest
            return {"stages":reports}
        obs=report["readings"]
        prev=readings(src,tool)
        renamed=("--replace-needed" in argv)
        rename=lambda n: NEW if n==SONAME and renamed else n
        assert obs["needed"]==[rename(n) for n in prev["needed"]]
        assert obs["vn_file_and_versions"]==[[rename(n),versions] for n,versions in prev["vn_file_and_versions"]]
        assert obs["runpath"]==(REQUESTED if "--set-rpath" in argv else prev["runpath"])
        src=dst
        trial=run(src,check=False)
        reports[-1]["process_status"]=trial.returncode
        if i+1<len(stages):
            assert trial.returncode==127 and (NEW if renamed else SONAME).encode() in trial.stderr
        else:
            assert (trial.returncode,trial.stdout)==(0,b"42 79")
    old_exe=src.relative_to(prefix)
    moved=prefix.with_name(prefix.name+"-moved")
    prefix.rename(moved)
    final=moved/old_exe
    assert run(final).stdout==b"42 79"
    process=live(final,w,moved/"bin"/"original")
    strings=fixed_paths(w,final,original_obs["path_va"],REQUESTED)
    provider=moved/"lib"/NEW
    trace=run(final,env=FIXED|{"LD_TRACE_LOADED_OBJECTS":"1"}).stdout.decode().splitlines()
    elected,=(line.split()[2] for line in trace if line.strip().startswith(NEW+" => "))
    assert Path(elected).samefile(provider)
    assert run(tool,"--print-soname",provider).stdout.decode()==NEW+"\n"
    provider.unlink()
    withdrawn=run(final,check=False)
    assert withdrawn.returncode==127 and NEW.encode() in withdrawn.stderr
    shutil.copy2(w/NEW,provider)
    assert run(final).stdout==b"42 79"
    return {"stages":reports,"moved":{"elected":"lib/"+NEW,"stdout":"42 79","readings":process,"fixed_path":strings,
                    "withdrawn_status":withdrawn.returncode,"restored_stdout":"42 79"}}

def experiment(w,occurrence):
    script=prepare(w)
    editors={"selected":LEAN,"versioned":LEAN.with_name("patchelf-versioned"),"upstream":w/"upstream"}
    assert sha(editors["versioned"])==REF and sha(LEAN)=="291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
    if occurrence:
        assert sha(occurrence)==OCC
        editors["occurrence"]=occurrence
    cases={"rename-set":[RENAME,SET],"set-rename":[SET,RENAME],"combined":[RENAME+SET],"reversed":[SET+RENAME]}
    original=w/"versioned/existing/vexe-lld"
    out={"fixture":sha(original),"original_readings":readings(original,LEAN),"upstream_script":script,"subjects":{}}
    for label,tool in editors.items():
        rows={order:case(w,label,tool,order,jobs) for order,jobs in cases.items()}
        assert rows["combined"]==rows["reversed"]
        out["subjects"][label]={"native":sha(tool),"cases":rows}
    # Classify physical bytes separately from the public names and running provider.
    for label,record in out["subjects"].items():
        files=[]
        for order in ("rename-set","set-rename","combined"):
            end=record["cases"][order]["stages"]
            if end[-1]["status"]: break
            files.append((w/(label+"-"+order+"-moved")/"bin"/("after"+str(len(end)-1))).read_bytes())
        if len(files)==3:
            record["final_bytes"]={"sizes":[len(f) for f in files],"combined_equals_set_rename":files[2]==files[1],
                "rename_set_equals_set_rename":files[0]==files[1],"overlap_difference_count":sum(a!=b for a,b in zip(*files[:2]))}
            if record["final_bytes"]["overlap_difference_count"]<=16:
                record["final_bytes"]["differences"]=[[i,a,b] for i,(a,b) in enumerate(zip(*files[:2])) if a!=b]
    for label in ("versioned",*(["occurrence"] if occurrence else [])):
        data=out["subjects"][label]
        assert data["final_bytes"]["combined_equals_set_rename"] and data["final_bytes"]["overlap_difference_count"]==3
        for order,saved in data["cases"].items():
            expected=OLD if order=="rename-set" else REQUESTED
            assert saved["moved"]["fixed_path"]["original"]==(expected+"\0").encode().hex()
    if occurrence:
        assert out["subjects"]["occurrence"]["cases"]==out["subjects"]["versioned"]["cases"]
    return out

if __name__=="__main__":
    opts=argparse.ArgumentParser()
    opts.add_argument("--occurrence",type=Path)
    args=opts.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-rename-package-") as w:
        print(json.dumps(experiment(Path(w),args.occurrence.resolve() if args.occurrence else None),indent=2,sort_keys=True))
