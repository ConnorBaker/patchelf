"""Build distinct SONAME providers, edit real NEEDEDs, and move the entire package."""
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
store=Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib")
ld=store/"ld-linux-aarch64.so.1"
cache=Path.home()/".cache/patchelf-research"
native="31a06eaba9c809edcdd3d1b6ccae825c9aaf3f2d1a565a1944451e56535dbcf1"
ref=cache/"retired-experiments/suite-native-parents-20261120/linked-inputs/direct/reference-patchelf"
bare="libordered_choice.so"
direct="$ORIGIN/../vendor/explicit.so"
env={"LC_ALL":"C"}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def cmd(*args,**kw): return subprocess.check_output(args,**kw)
def package(tmp,editor):
    root=tmp/"pkg"
    for d in ("bin","lib","vendor"): (root/d).mkdir(parents=True,exist_ok=True)
    for folder,name,value in [("lib",bare,11),("vendor","explicit.so",22)]:
        cmd("cc","-fPIC","-nostdlib","-shared","-Wl,-soname,"+bare,"-o",root/folder/name,"-xc","-",
            input=f"int resident_choice(void) {{ return {value}; }}".encode())
    shutil.copyfile(store/"libc.so.6",root/"lib/libc.so.6")
    base=root/"bin/bare"
    cmd("cc",here/"main.c","-o",base,"-L"+str(root/"lib"),"-Wl,-rpath,$ORIGIN/../lib",
        "-Wl,--dynamic-linker,"+str(ld),"-l:"+bare)
    def edit(out,src,op):
        dest=root/"bin"/out
        cmd(editor,*op,"--output",dest,src)
        dest.chmod(0o755)
        return dest
    edit("direct-first",base,["--add-needed",direct])
    solo=edit("direct-only",base,["--replace-needed",bare,direct])
    edit("bare-first",solo,["--add-needed",bare])
    moved=tmp/"moved"; root.rename(moved)
    results={}
    expected={"bare":(11,["lib/"+bare],[bare]),"direct-only":(22,["vendor/explicit.so"],[direct]),
              "direct-first":(22,["vendor/explicit.so"],[direct,bare]),
              "bare-first":(11,["lib/"+bare,"vendor/explicit.so"],[bare,direct])}
    for label,(value,mapped,needs) in expected.items():
        exe=moved/"bin"/label
        tags=cmd("readelf","-dW",exe,text=True)
        registered=re.findall(r"\(NEEDED\).*?\[(.*?)\]",tags)
        assert registered==needs+["libc.so.6"] and re.search(r"\(RUNPATH\).*?\[\$ORIGIN/\.\./lib\]",tags)
        def launch():
            proc=subprocess.run([exe],env=env,text=True,capture_output=True)
            ls=proc.stdout.splitlines()
            return [proc.returncode,int(ls[0]) if ls else None,[str(Path(p).resolve().relative_to(moved)) for p in ls[1:]]]
        record={"needed":registered,"normal":launch()}
        assert record["normal"]==[0,value,mapped],record
        for key,file in [("local_withdrawn",moved/"lib"/bare),("direct_withdrawn",moved/"vendor/explicit.so")]:
            saved=file.with_suffix(".held");file.rename(saved)
            try: record[key]=launch()
            finally: saved.rename(file)
        assert (record["local_withdrawn"][0]==0)==(label in ("direct-first","direct-only"))
        assert (record["direct_withdrawn"][0]==0)==(label=="bare")
        if label=="direct-first":
            vendor=moved/"vendor/explicit.so"
            saved=vendor.with_suffix(".held"); vendor.rename(saved)
            try:
                cmd(editor,"--set-soname","libother.so","--output",vendor,saved)
                assert "Library soname: [libother.so]" in cmd("readelf","-dW",vendor,text=True)
                record["different_soname"]=launch()
                assert record["different_soname"]==[0,22,["vendor/explicit.so","lib/"+bare]]
            finally: saved.replace(vendor)
        results[label]=record
    return results

with TemporaryDirectory() as t:
    tmp=Path(t); lean=tmp/"editor"
    cmd("zstd","-qd","-o",lean,cache/"verified-native"/native/"patchelf.zst")
    lean.chmod(0o755); assert sha(lean)==native
    out={}
    for i,editor in enumerate([ref,lean]):
        out[sha(editor)]=package(tmp/str(i),editor)
    assert len(out)==2 and list(out.values())[0]==list(out.values())[1]
    print(json.dumps(out,indent=2))
