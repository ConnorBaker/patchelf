"""Request a mode change and a genuinely new spelling together."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

p = argparse.ArgumentParser(description=__doc__)
for name in ("providers", "editor", "qemu", "sysroot", "out"):
    p.add_argument(name, type=Path)
a = p.parse_args()
work = a.out.resolve()
work.mkdir(exist_ok=False)
for subdir, source in (("a","a"),("c","a"),("override","override")):
    shutil.copytree(a.providers / source, work / subdir)
env = {"PATH":"/usr/bin:/bin", "LANG":"C"}
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def worlds(path):
    return [subprocess.run([a.qemu,"-L",a.sysroot,*flags,path],env=env,
                           capture_output=True,timeout=30).returncode
            for flags in ([],["-E",f"LD_LIBRARY_PATH={work}/override"])]
def call(*args):
    return subprocess.run([a.editor,*args],env=env,capture_output=True,text=True,timeout=30)

report={"editor":sha(a.editor),"cases":{}}
for base in ("main-rp","main-run","shadow-rp","shadow-run"):
    src=work/base
    shutil.copy2(a.providers/base,src)
    assert b"$ORIGIN/c" not in src.read_bytes()
    goal=29 if base.endswith("-rp") else 15
    flags=[] if goal==29 else ["--force-rpath"]
    dst=work/(base+".out")
    result=call(*flags,"--set-rpath","$ORIGIN/c","--output",dst,src)
    record={"input":sha(src),"goal":goal,"before":worlds(src),"rc":result.returncode,"error":result.stderr.strip()}
    if result.returncode==0:
        dst.chmod(0o755)
        record.update(output=sha(dst),printed=call("--print-rpath",dst).stdout.strip(),after=worlds(dst))
        assert record["printed"]=="$ORIGIN/c" and record["after"]==([35,35] if goal==15 else [127,88])
        again=work/(base+".again")
        assert call(*flags,"--set-rpath","$ORIGIN/c","--output",again,dst).returncode==0
        assert again.read_bytes()==dst.read_bytes()
    else:
        assert not dst.exists()
    report["cases"][base]=record
assert all(report["cases"][key]["rc"]==0 for key in ("main-rp","main-run"))
print(json.dumps(report,indent=2))
