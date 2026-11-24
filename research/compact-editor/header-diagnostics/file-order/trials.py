from pathlib import Path
import sys, hashlib, json, os, re, struct, shutil, subprocess
w=Path.cwd()
sys.path.insert(0, str(w/"editor/tests"))
from resolution_note import NOTES
env=dict(os.environ,LC_ALL="C")
for k in ("PATCHELF_DEBUG","LD_LIBRARY_PATH","LD_PRELOAD"): env.pop(k,None)
def run(*a,**kw):
    return subprocess.run(a,check=True,capture_output=True,env=env,**kw)
for name,value in [("A",31),("B",79)]:
    dest=w/name;dest.mkdir(exist_ok=True)
    run("cc","-fuse-ld=bfd","-nostdlib","-fPIC","-shared","-Wl,-soname,libevents.so.1","-xc","-","-o",dest/"libevents.so.1",input=f"int package_value(void){{return {value};}}".encode())
(w/"empty").mkdir(exist_ok=True)
old=str(w/"A")+":"+str(w/"empty")
new=str(w/"B")
equiv=str(w/"A")+":"+str(w/"empty")
lib="libevents.so.1"
for suffix,initial in [("",""),("old",old),("new",new)]:
    flags=["-Wl,-rpath,"+initial] if suffix else []
    run("cc","-fuse-ld=bfd","-shared","-nostdlib","-fPIC","-Wl,--hash-style=both",*flags,"-xc","-","-x","none",w/"A"/lib,"-o",w/("original"+suffix+".so"),input=b"extern int package_value(void); int observed(void){return package_value();}")
probe=NOTES+r"""
int main(int argc, char **argv) {
    void *handle=dlopen(argv[1], RTLD_NOW);
    int (*observed)(void)=handle ? dlsym(handle, "observed") : NULL;
    if (!observed) return 2;
    dl_iterate_phdr(notes,argv[1]);
    printf("provider %d\n",observed());
}
"""
run("cc","-xc","-","-ldl","-o",w/"call",input=probe.encode())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def sanitize(s):
    return s.replace(str(w),"$WORK")
def execute(tool,mode,cmd,source="old",setup=None):
    first=w/"first";last=w/"last";out=w/"out"
    for p in first,last:
        shutil.copyfile(w/("original"+source+".so"),p)
        os.utime(p,ns=(10**9,10**9))
    out.write_bytes(b"sentinel")
    if setup: setup(tool)
    initial=digest(first)
    venv=dict(env)
    if mode=="option": cmd=["--debug",*cmd]
    if mode=="environment": venv["PATCHELF_DEBUG"]=""
    p=subprocess.run([tool,*cmd],capture_output=True,env=venv)
    path=first
    if "--output" in cmd and cmd[cmd.index("--output")+1]=="out" and out.read_bytes()!=b"sentinel": path=out
    fresh=run(tool,"--print-rpath",path).stdout
    app=subprocess.run([w/"call",path],env=env,capture_output=True)
    sections=run("readelf","-SW",path).stdout.decode()
    section=re.search(r"\.note\.nixos\.ldcache\s+NOTE\s+\S+\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)",sections)
    observation=app.stdout.decode().splitlines()
    if section:
        pos,size=(int(n,16) for n in section.groups())
        descriptor=lib.encode()+b"\0="+os.fsencode(w/"A"/lib)+b"\0\0"
        record=struct.pack("<III6s2x",6,len(descriptor),0x63a86cb6,b"NixOS\0")+descriptor
        assert path.read_bytes()[pos:pos+size]==record+bytes(-len(record)%4)
        assert observation.pop(0)=="cache "+descriptor.hex()
    assert len(observation)==(app.returncode==0)
    guest=observation[0].removeprefix("provider ") if observation else f"exit {app.returncode}"
    return dict(status=p.returncode,stdout=sanitize(p.stdout.decode()),stderr=sanitize(p.stderr.decode()),first_changed=initial!=digest(first),first_mtime=first.stat().st_mtime_ns==10**9,last_untouched=last.stat().st_mtime_ns==10**9,out_sentinel=out.read_bytes()==b"sentinel",guest=guest,path=sanitize(fresh.decode().rstrip("\n")),named=bool(section),mapped_note_verified=bool(section))
def setup_repeat(tool): run(tool,"--build-resolution-cache","first")
trials={
 "print-set":(["--print-rpath","--set-rpath",new,"first","missing","last"],"old",None),
 "bare-set":(["--set-rpath",new,"first","missing","last"],"old",None),
 "print-shrink":(["--print-rpath","--shrink-rpath","first","missing","last"],"old",None),
 "first-build":(["--build-resolution-cache","first","missing","last"],"old",None),
 "repeat-build":(["--build-resolution-cache","first","missing","last"],"old",setup_repeat),
 "first-set":(["--print-rpath","--set-rpath",new,"first"],"",None),
 "first-empty-set":(["--print-rpath","--set-rpath","","first"],"",None),
 "tag-only":(["--print-rpath","--force-rpath","--set-rpath",new,"first"],"new",None),
 "add":(["--print-rpath","--add-rpath",new,"first"],"old",None),
 "identity":(["--print-rpath","--set-rpath",new,"--output","out","first"],"new",None),
 "write-error":(["--print-rpath","--set-rpath",new,"--output","no-directory/out","first"],"old",None),
 "multi-out":(["--print-rpath","--set-rpath",new,"--output","out","first","last"],"old",None),
 "duplicate":(["--print-rpath","--set-rpath",new,"first","first"],"old",None),
}
tools={"upstream":w/"upstream/patchelf","selected":w/"selected","candidate":w/"editor/.lake/build/bin/patchelf"}
all={}
for name,(args,source,prepare) in trials.items():
    all[name]={}
    for label,tool in tools.items():
        modes={mode:execute(tool,mode,args,source,prepare) for mode in ("quiet","option","environment")}
        assert modes["option"]==modes["environment"],(name,label,modes)
        assert {k:v for k,v in modes["quiet"].items() if k!="stderr"}=={k:v for k,v in modes["option"].items() if k!="stderr"},(name,label)
        all[name][label]=modes
    x,y,z=[all[name][k]["option"] for k in tools]
    def events(result):
        prefixes = ("patching ELF file '", "new rpath is '", "resolved ", "resolution cache already up to date",
                    "removing directory '", "writing ", "not modified, but alwaysWrite=true", "patchelf:")
        return [line for line in result["stderr"].splitlines() if line.startswith(prefixes)]
    same_file = lambda case: {k:v for k,v in case.items() if k != "stderr"}
    assert same_file(x) == same_file(y) == same_file(z), (name, x, y, z)
    assert events(x) == events(z), (name, events(x), events(z))
    wanted = {"print-set": "79", "bare-set": "79", "print-shrink": "31", "first-build": "31",
              "repeat-build": "31", "first-set": "79", "first-empty-set": "exit 2", "tag-only": "79",
              "add": "31", "identity": "79", "write-error": "31", "multi-out": "31", "duplicate": "79"}
    assert z["guest"] == wanted[name] and z["last_untouched"]
    if "missing" in args:
        assert z["status"] == 1 and events(z)[-1] == "patchelf: getting info about 'missing': No such file or directory"
    if name in ("first-build","repeat-build"): assert z["named"]
    if name == "duplicate": assert z["stdout"].splitlines() == ["$WORK/A:$WORK/empty", "$WORK/B"]
    if name == "tag-only": assert z["first_changed"] and not any(l.startswith("new rpath") for l in events(z))
    print(name,x["status"],y["status"],z["status"],"old/new stderr",y["stderr"].splitlines(),z["stderr"].splitlines())
(w/"results.json").write_text(json.dumps(all,indent=2))

raw={}
for label,tool in tools.items():
    shutil.copyfile(w/"originalold.so",w/"first")
    args=[b"--debug",b"--print-rpath",b"--set-rpath",os.fsencode(new)+b":/raw-\xff",
          b"--output",b"no-directory-\xff/out",b"first"]
    result=subprocess.run([tool,*args],capture_output=True,env=env)
    assert result.returncode==1 and result.stdout==os.fsencode(old)+b"\n"
    assert b"writing no-directory-\xff/out\npatchelf: open: No such file or directory\n" in result.stderr
    assert digest(w/"first")==digest(w/"originalold.so") and not (w/"no-directory-\udcff").exists()
    assert (b"new rpath is '"+os.fsencode(new)+b":/raw-\xff'\n" in result.stderr) == (label!="selected")
    # Pipe both descriptors to one open file description, testing the actual process buffering.
    mixed=subprocess.run([tool,"--debug","--print-rpath","--set-rpath",new,"first","missing","last"],
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
    assert mixed.returncode==1
    old_line=os.fsencode(old)+b"\n"
    failure=b"patchelf: getting info about 'missing': No such file or directory\n"
    assert mixed.stdout.endswith(failure+old_line)
    raw[label]={"bad_output":sanitize(result.stderr.decode(errors="backslashreplace")),
                "merged":sanitize(mixed.stdout.decode())}
(w/"raw.json").write_text(json.dumps(raw,indent=2))
