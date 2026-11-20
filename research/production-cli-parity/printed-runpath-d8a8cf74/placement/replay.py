"""Replay on native AArch64, with d8a8cf74 and Cli libraries in LEAN_PATH."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
for k in ("cpp","eff4","d8a","lean","work"):
    parser.add_argument(k,type=Path)
a=parser.parse_args()
work=a.work.resolve()
work.mkdir(exist_ok=True)
assert not any(work.iterdir())
with tarfile.open(here.parent/"case26.tar.gz") as archive:
    for src,dest in (("app","app"),("libdep.so.0","dep.so.0")):
        (work/dest).write_bytes(archive.extractfile(src).read())
source=work/"app"
result={}
for label,path in (("exact","/lib/x:/tmp/patchelf-property.TM0Itt/c26"),
                   ("origin","/no/provider/aaaaaaaaaaaaaaaaaaaaa:$ORIGIN")):
    data={}
    for editor,exe in (("cpp",a.cpp),("eff4",a.eff4),("d8a",a.d8a)):
        for size in ([None,8192,16384,32768,65536] if editor=="d8a" else [None]):
            opts=["--page-size",str(size)] if size else []
            name=editor+str(size or "")
            dst=work/(label+"-"+name)
            p=subprocess.run([exe,*opts,"--set-rpath",path,"--output",dst,source],capture_output=True,text=True)
            if editor=="d8a" and size is None:
                assert p.returncode and not dst.exists()
                data[name]={"error":p.stderr.strip()}
                continue
            p.check_returncode()
            check=subprocess.check_output([a.lean,"--run",here/"Check.lean",source,path,dst],text=True).strip()
            assert check.endswith("accepted="+("false" if editor=="eff4" else "true"))
            row={"size":dst.stat().st_size,"sha256":hashlib.sha256(dst.read_bytes()).hexdigest(),"check":check}
            if label=="origin":
                env={k:v for k,v in os.environ.items() if not k.startswith("LD_")}
                row["provider"]=subprocess.check_output([dst],env=env,text=True).strip()
                assert row["provider"]=="42"
            data[name]=row
    result[label]=data
print(json.dumps(result,indent=2,sort_keys=True))
