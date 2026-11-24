"""Check both sides of a real auditwheel repair and the dynamic provider of a versioned call."""
import base64
import ctypes
import csv
import gzip
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import runpy
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from elftools.elf.elffile import ELFFile

HERE = Path(__file__).resolve()
REPO = next(p for p in HERE.parents if (p / "editor/Main.lean").is_file())
BUILDER = REPO / "research/compact-editor/version-interface/source-domain/wheels.py"
PACKAGE = runpy.run_path(str(BUILDER))
OLD = PACKAGE["OLD"]
REV = "ae6211e8284d19e81bcae6da2c3ed45bfc964352"
MASTER = "2b4b49d36b62690860414dd127f567be4f1f3208"
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()


def view(file):
    with file.open("rb") as stream:
        elf = ELFFile(stream)
        dynamic = elf.get_section_by_name(".dynamic")
        pool = elf.get_section(dynamic["sh_link"])
        rows = [(t.entry.d_tag,t.entry.d_val,pool.get_string(t.entry.d_val))
                for t in dynamic.iter_tags() if t.entry.d_tag in {"DT_NEEDED","DT_RPATH","DT_RUNPATH","DT_SONAME"}]
        ver = elf.get_section_by_name(".gnu.version_r")
        defs = elf.get_section_by_name(".gnu.version_d")
        return {"dynamic": rows, "version_definitions": [(d["vd_ndx"], d["vd_flags"], [a.name for a in aux])
                for d,aux in defs.iter_versions()] if defs else [], "version_file": [(v["vn_file"], v.name, [a.name for a in aux])
                for v,aux in ver.iter_versions()] if ver else []}


def tagged(image,tag):
    return [(index,name) for kind,index,name in image["dynamic"] if kind==tag]


def process(site, target, absent=None):
    proc = sp.run([sys.executable,"-B",HERE,"--observe",target],cwd="/",
                  env={"PYTHONPATH":str(site),"PATH":os.defpath,"LC_ALL":"C"},capture_output=True,text=True)
    if absent:
        error=proc.stderr.splitlines()[-1] if proc.stderr else ""
        assert proc.returncode and absent in error,(absent,proc)
        assert ("not found" if absent=="RELOC_1" else "No such file") in error,error
        return {"exit":proc.returncode,"loader_error":proc.stderr.splitlines()[-1]}
    assert proc.returncode==0,proc.stderr
    answer,owner,subscriber=json.loads(proc.stdout)
    assert answer==73 and subscriber==107
    return {"exit":proc.returncode,"answer":answer,"actual_provider":owner,"subscriber":subscriber}


def observe(target):
    import relocprobe
    lib=ctypes.CDLL(str(Path(relocprobe.__file__).with_name("engine.so")))
    libc=ctypes.CDLL(None)
    libc.dlvsym.argtypes=[ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p]
    libc.dlvsym.restype=ctypes.c_void_p
    ptr=libc.dlvsym(lib._handle,b"relocanswer",b"RELOC_1")
    class Info(ctypes.Structure):
        _fields_=[("file",ctypes.c_char_p),("base",ctypes.c_void_p),("symbol",ctypes.c_char_p),("addr",ctypes.c_void_p)]
    info=Info();libc.dladdr.argtypes=[ctypes.c_void_p,ctypes.POINTER(Info)]
    assert ptr and libc.dladdr(ptr,ctypes.byref(info))
    assert ctypes.CFUNCTYPE(ctypes.c_int)(ptr)()==relocprobe.answer()
    print(json.dumps([relocprobe.answer(),os.path.realpath(info.file).decode(),ctypes.c_ubyte.in_dll(lib,target).value]))


def repaired(d, tool, wheel, new):
    d.mkdir();exe=d/"patchelf";shutil.copy2(tool,exe)
    trace=d/"trace"; house=d/"wheels"
    cmd=[sys.executable,"-m","auditwheel","repair","--plat","manylinux_2_39_aarch64","-w",house,wheel]
    env={"PATH":str(d)+":"+os.defpath,"LC_ALL":"C","HOME":str(d)}
    result=sp.run(["strace","-f","-qq","-s","4096","-e","execve","-o",trace,*cmd],env=env,capture_output=True)
    assert result.returncode==0,result.stderr.decode()
    calls=[]
    for line in trace.read_text().splitlines():
        if f'execve("{exe}", [' in line and line.endswith("= 0"):
            args=json.loads("["+line.split('", [',1)[1].split("], ",1)[0]+"]")[1:]
            calls.append(args if args==["--version"] else args[:-1]+[Path(args[-1]).name])
    assert calls==[["--version"],["--print-rpath","engine.so"],
                   ["--set-soname",new,"--remove-rpath",new],
                   ["--replace-needed",OLD,new,"--force-rpath","--set-rpath","$ORIGIN/../relocprobe.libs","engine.so"]],calls
    artifact,=house.glob("*.whl")
    site=d/"install"
    sp.run([sys.executable,"-m","pip","--disable-pip-version-check","install","--no-deps","--no-index","--no-compile","--target",site,artifact],check=True,capture_output=True)
    moved=d/"moved";site.rename(moved);assert not site.exists()
    inp=moved/"relocprobe/engine.so";lib=moved/"relocprobe.libs"/new
    with ZipFile(artifact) as z:
        record,=[f for f in z.namelist() if f.endswith(".dist-info/RECORD")]
        rows={n:(digest,size) for n,digest,size in csv.reader(z.read(record).decode().splitlines())}
        for f in (inp,lib):
            name=f.relative_to(moved).as_posix()
            data=f.read_bytes();encoded=base64.urlsafe_b64encode(hashlib.sha256(data).digest()).decode().rstrip("=")
            assert rows[name]==("sha256="+encoded,str(len(data))) and z.read(name)==data
    client,provider=view(inp),view(lib)
    assert [name for _,name in tagged(provider,"DT_SONAME")]==[new]
    assert any("RELOC_1" in labels for _,_,labels in provider["version_definitions"])
    assert new in dict(tagged(client,"DT_NEEDED")).values() and OLD not in dict(tagged(client,"DT_NEEDED")).values()
    assert [v for _,v,vs in client["version_file"] if "RELOC_1" in vs]==[new]
    assert [s for _,s in tagged(client,"DT_RPATH")]==["$ORIGIN/../relocprobe.libs"] and not tagged(client,"DT_RUNPATH")
    return moved,lib,dict(native=sha(exe),version=sp.check_output([exe,"--version"],text=True).strip(),argv=calls,wheel=sha(artifact),importer_sha256=sha(inp),provider_sha256=sha(lib),importer=client,provider=provider)


def compare(work,natives):
    wheel,donor=PACKAGE["make"](work,False,True)
    new="librelocanswer-"+sha(donor/OLD)[:8]+".so.1"
    engine=work/"engine.so"
    with ZipFile(wheel) as z:assert z.read("relocprobe/engine.so")==engine.read_bytes()
    src=view(engine);provider_src=view(donor/OLD)
    assert any(n==OLD for _,n in tagged(src,"DT_NEEDED")) and any(n==OLD and "RELOC_1" in vs for _,n,vs in src["version_file"])
    assert tagged(provider_src,"DT_SONAME")[0][1]==OLD
    wrong=work/"wrong-version.so";script=work/"wrong.map";script.write_text("RELOC_2 { global: relocanswer; local: *; };")
    sp.run(["cc","-fPIC","-shared","-Wl,-soname,"+new,"-Wl,--version-script="+str(script),"-x","c","-","-o",wrong],
           input=b"int relocanswer(void){return 97;}",check=True)
    both={k:repaired(work/k,n,wheel,new) for k,n in natives.items()}
    replace=lambda n:new if n==OLD else n
    with engine.open("rb") as f:
        e=ELFFile(f); section=e.get_section_by_name(".dynamic"); pool=e.get_section(section["sh_link"]).data()
    target_bytes=new.encode()+bytes(1)
    positions=[i for i in range(len(pool)) if pool.startswith(target_bytes,i)]
    assert positions
    for _,_,profile in both.values():
        assert [n for _,n in tagged(profile["importer"],"DT_NEEDED")]==[replace(n) for _,n in tagged(src,"DT_NEEDED")]
        assert [(n,vs) for _,n,vs in profile["importer"]["version_file"]]==[(replace(n),vs) for _,n,vs in src["version_file"]]
    original=work/"original-site"
    sp.run([sys.executable,"-m","pip","--disable-pip-version-check","install","--no-index","--no-deps","--no-compile","--target",original,wheel],check=True,capture_output=True)
    original_owner=process(original,new);assert Path(original_owner["actual_provider"])==donor/OLD
    donor.rename(work/"vacated")
    negative=process(original,new,OLD)
    for site,lib,profile in both.values():
        live=process(site,new);assert Path(live["actual_provider"])==lib
        save=site.parent/"withdrawn";lib.rename(save)
        missing=process(site,new,new)
        shutil.copyfile(wrong,lib);mismatch=process(site,new,"RELOC_1")
        save.replace(lib);assert process(site,new)==live
        profile["process"]={"moved":live,"withdrawn":missing,"same_soname_wrong_version":mismatch,"restored":live}
    return dict(original_wheel=sha(wheel),original_resident_target_indexes=positions,library_name=new,source_engine=sha(engine),source_provider=sha(work/"vacated"/OLD),source_fields=src,source_provider_fields=provider_src,original_process=original_owner,original_after_withdrawal=negative,profiles={k:v[2] for k,v in both.items()})


if __name__=="__main__":
    if sys.argv[1]=="--observe":
        observe(sys.argv[2]);sys.exit()
    native,master,out=(Path(x).resolve() for x in sys.argv[1:])
    direct=REPO/"research/compact-editor/resolution-note/repeat/direct-resident-names.json"
    assert json.loads(direct.read_text())["editor_sha256"]==sha(native)=="7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b"
    with TemporaryDirectory(prefix="wheel-versioned-relocation-") as d:
        result=compare(Path(d),{"candidate":native,"reference":master})
    aw=Path(importlib.metadata.distribution("auditwheel").locate_file("auditwheel"))
    result.update(ordinary=REV,upstream=MASTER,cold_build_sha256=sha(direct),host=platform.platform(),
                  auditwheel={n:sha(aw/n) for n in ("repair.py","patcher.py")},versions={n:importlib.metadata.version(n) for n in ("auditwheel","pip","pyelftools","packaging")},
                  source_sha256={n:hashlib.sha256(sp.check_output(["git","-C",REPO,"show",MASTER+":src/"+n])).hexdigest() for n in ("patchelf.cc","patchelf.h","elf.h")},
                  reference_build=["git archive "+MASTER,"./bootstrap.sh","./configure","make -C src -j2"],
                  version_file=sp.check_output(["git","-C",REPO,"show",MASTER+":version"],text=True).strip(),
                  scripts={str(f.relative_to(REPO)):sha(f) for f in (BUILDER,BUILDER.parent.parent/"replay.py",HERE)})
    out.write_bytes(gzip.compress((json.dumps(result,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
