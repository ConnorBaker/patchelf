"""Cross duplicate search-path ordering with a real competing loader directory."""
import hashlib
import json
import re
import shutil
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from installed_bash import NEW, ORIGINAL, paths, dynamic

source=Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash")
cache=Path.home()/".cache/patchelf-research"
sha=lambda b:hashlib.sha256(b).hexdigest()
editor_sha="31a06eaba9c809edcdd3d1b6ccae825c9aaf3f2d1a565a1944451e56535dbcf1"

def run(root):
    b=source.read_bytes(); assert sha(b)==ORIGINAL
    [(t,old)]=paths(b)
    pkg=root/"pkg"; (pkg/"lib").mkdir(parents=True); (pkg/"bin").mkdir()
    ext=root/"competitor"; ext.mkdir()
    ns=("libc.so.6","libdl.so.2")
    for d in [pkg/"lib",ext]:
        for n in ns: shutil.copyfile(Path(old)/n,d/n)
    editor=root/"editor"
    subprocess.run(["zstd","-qd","-o",editor,cache/"verified-native"/editor_sha/"patchelf.zst"],check=True)
    editor.chmod(0o755); assert sha(editor.read_bytes())==editor_sha
    rs,_=dynamic(b); z=next(i for i,row in enumerate(rs) if row[1]==0)
    assert rs[z+1][1]==0
    oldidx=next(row[2] for row in rs if row[1]==29)
    raw=bytearray(b); struct.pack_into("<qQ",raw,rs[z][0],29,oldidx)
    original=root/"duplicate"; original.write_bytes(raw)
    def edit(label,prev,flags):
        out=root/label
        subprocess.run([editor,*flags,"--output",out,prev],check=True,capture_output=True)
        return out
    force=["--force-rpath","--set-rpath",NEW]
    edited=edit("set",original,["--set-rpath",NEW])
    forced=edit("force",edited,force)
    twice=edit("twice",forced,force)
    three=edit("three",twice,force)
    absent=edit("removed",edited,["--remove-rpath"])
    one=edit("one",absent,force)
    stages={p.name:p.read_bytes() for p in [edited,forced,twice,three,absent,one]}
    # Hold both real pool indices and the rest of the ELF fixed.
    rs,_=dynamic(stages["set"])
    pairs=[(i,v) for i,t,v in rs[:next(j for j,r in enumerate(rs) if r[1]==0)] if t==29]
    assert len(pairs)==2
    for k,tags,idx in [("double_R", [15,15],[0,1]),("reversed_R",[15,15],[1,0]),
                        ("R_local_RUN_old",[15,29],[1,0]),("RUN_local_R_old",[29,15],[1,0])]:
        bb=bytearray(stages["set"])
        for (pos,_),tag,i in zip(pairs,tags,idx): struct.pack_into("<qQ",bb,pos,tag,pairs[i][1])
        stages[k]=bytes(bb)
    moved=root/"moved"; pkg.rename(moved); exe=moved/"bin/bash"
    records={}
    for label,bb in stages.items():
        exe.write_bytes(bb); exe.chmod(0o755)
        rows=paths(bb); chosen=next((r for r in reversed(rows) if r[0]==29),None)
        chosen=chosen or next((r for r in reversed(rows) if r[0]==15),None)
        rec={"sha":sha(bb),"paths":rows,"selected":chosen,"providers":{}}
        for envtag,e in [("clean",{}),("competing",{"LD_LIBRARY_PATH":str(ext)})]:
            env={"LC_ALL":"C",**e}
            v=subprocess.check_output([exe,"--noprofile","--norc","-c",'printf %s "$BASH_VERSION"'],env=env).decode()
            assert v=="5.3.20(1)-release"
            trace=subprocess.check_output([exe],env={**env,"LD_TRACE_LOADED_OBJECTS":"1"}).decode()
            actual={}
            for n in ns:
                p=Path(re.search(r"^\s*"+re.escape(n)+r" => (.*?) \(",trace,re.M)[1]).resolve()
                actual[n]=("package" if p==moved/"lib"/n else "external" if p==ext/n else "store" if p==Path(old)/n else str(p))
            expected="external" if envtag=="competing" and (chosen is None or chosen[0]==29) else "package" if chosen and chosen[1]==NEW else "store"
            assert set(actual.values())=={expected},(rows,envtag,actual,expected)
            rec["providers"][envtag]=actual
        records[label]=rec
    assert source.read_bytes()==b
    return records

with TemporaryDirectory() as d: print(json.dumps(run(Path(d)),indent=2))
