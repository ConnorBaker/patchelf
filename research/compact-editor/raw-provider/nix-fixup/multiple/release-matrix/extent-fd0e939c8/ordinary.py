"""Compare three already-built ordinary commands on a pinned, configured upstream test tree."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

def digest(path):
    return hashlib.file_digest(path.open("rb"), "sha256").hexdigest()

def main():
    p = argparse.ArgumentParser()
    for arg in ["stage","repo","profile","candidate","previous","reference"]:
        p.add_argument(arg)
    a = p.parse_args()
    root,repo=Path(a.stage).resolve(),Path(a.repo).resolve()
    stock=root/("stock-"+a.profile)
    shutil.copytree(root/"configured",stock,symlinks=True)
    tmp=root/("tmp-"+a.profile)
    tmp.mkdir()
    paths="/usr/bin:/bin"
    if a.profile=="zsh":
        paths=str(root/"zsh/bin")+":"+paths
        subprocess.run(["zsh","-fc","zmodload zsh/zpty"],env={**os.environ,"PATH":paths},check=True)
    env={**os.environ,"TMPDIR":str(tmp),"SEED":"2085591","ITERS":"25","LC_ALL":"C","PATH":paths}
    entries=subprocess.check_output(["git","-C",repo,"ls-tree","-rz","2b4b49d36b62690860414dd127f567be4f1f3208","tests"]).split(b"\0")[:-1]
    assert len(entries)==105
    names = (Path(__file__).resolve().parent / "ordinary-scripts.txt").read_text().splitlines()
    assert len(names) == len(set(names))
    for name in ("reference","previous","candidate"):
        exe=Path(getattr(a,name))
        shutil.rmtree(stock/"tests")
        subprocess.run(["tar","xf",root/"qa/pristine.tar","-C",stock],check=True)
        for entry in entries:
            m,filename=entry.split(b"\t"); f=stock/filename.decode()
            raw=f.read_bytes()
            assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest().encode()==m.split()[2],filename
            assert bool(f.stat().st_mode & 0o111)==(m.split()[0]==b"100755"), filename
        for make in [stock/"Makefile",stock/"src/Makefile",stock/"tests/Makefile",stock/"config.status"]:
            raw=make.read_bytes()
            new=re.sub(rb"/tmp/patchelf-[A-Za-z0-9._-]+/stock(?=[/\s\"']|$)",os.fsencode(stock),raw)
            if new!=raw:
                st=make.stat(); make.write_bytes(new); os.utime(make,ns=(st.st_atime_ns,st.st_mtime_ns))
        edit=stock/"src/patchelf"
        edit.unlink(missing_ok=True); shutil.copy(exe,edit); edit.chmod(0o755)
        result=subprocess.run(["make","-j1","check","TESTS="+" ".join(names)],cwd=stock,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        assert digest(edit)==digest(exe)
        out=result.stdout.decode(errors="replace")
        (root/f"ordinary-{a.profile}-{name}.log").write_bytes(result.stdout)
        ordered=re.findall(r"^(PASS|FAIL|SKIP|XFAIL|XPASS|ERROR): ([^\s]+)",out,re.M)
        tests={k:v for v,k in ordered}
        totals={k:int(n) for k,n in re.findall(r"^# (\w+):\s+(\d+)\s*$",out,re.M)}
        assert set(tests)==set(names) and totals["TOTAL"]==len(names)==len(ordered),(len(tests),totals,out[-1500:])
        selected=[p for k in names for p in [(stock/"tests")/(k+".log"),(stock/"tests")/(k+".trs")]]
        evidence={x.name:base64.b64encode(x.read_bytes()).decode() for x in sorted(selected)}
        evidence["make.check.stdout"]=base64.b64encode(result.stdout).decode()
        with gzip.GzipFile(root/f"ordinary-{a.profile}-{name}.raw.json.gz","wb",mtime=0) as w:
            w.write(json.dumps(evidence,sort_keys=True).encode())
        report=dict(tests=tests,ordered_verdicts=ordered,totals=totals,make_exit=result.returncode,native=digest(edit),restored_source_blobs=len(entries),automake_stdout_sha256=hashlib.sha256(result.stdout).hexdigest())
        (root/f"ordinary-{a.profile}-{name}.json").write_text(json.dumps(report,sort_keys=True))
        print(a.profile,name,totals,flush=True)
if __name__=="__main__":
    main()
