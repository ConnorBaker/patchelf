"""Replay local case 61 and query+SET on actual mapped marker bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
HERE=Path(__file__).resolve().parent
REPO=Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=HERE,text=True).strip())
SDK=Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin"
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("baseline",type=Path);ap.add_argument("--sdk",type=Path,default=SDK)
    ap.add_argument("--repair",type=Path);ap.add_argument("--report",type=Path);a=ap.parse_args()
    sdk=a.sdk.resolve();base=a.baseline.resolve()
    with tempfile.TemporaryDirectory(prefix="elf-restore-tail-") as tmp:
        d=Path(tmp); fixed=a.repair.resolve() if a.repair else d/"product"
        if not a.repair:
            fixed.mkdir()
            runpy.run_path(str(HERE.parent/"rebind.py"))["build"](sdk,base,fixed,REPO,extra={"Patchelf.Elf.FileTrailer":HERE/"restore.patch"})
        src=base/"Patchelf/Elf/FileTrailer.lean";before=src.read_text()
        assert hashlib.sha256(before.encode()).hexdigest()=="b253cd855ec57c0e445be16725078abc2202a3835cf7bfc90beb2554ba435b44"
        assert hashlib.sha256((fixed/"Patchelf/Elf/FileTrailer.lean").read_bytes()).hexdigest()=="b954faac634e46e156d6cf9b55bec37980ec138ef2eabd250d065dad6c66fa08"
        def env(lib):return {"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(d)+":"+str(lib)}
        def invoke(lib,*args):
            return subprocess.run([sdk/"lean","--run",*args],env=env(lib),cwd=d,text=True,capture_output=True)
        prior=before[before.index("def restore ("):].replace("def restore (","def selectedRestore (",1)
        (d/"Previous.lean").write_text("import Patchelf.Elf.FileTrailer\nnamespace Patchelf.Elf.FileTrailer\n"+prior)
        shutil.copyfile(HERE/"Compatible.lean",d/"Compatible.lean")
        for name in ["Previous","Compatible"]:
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],cwd=d,env=env(fixed),check=True)
        subprocess.run([sdk/"leanchecker","Compatible"],cwd=d,env=env(fixed),check=True)
        (d/"Main.lean").write_text("import Patchelf.Main\n")
        wrapper=d/"patchelf";wrapper.write_text("#!/bin/sh\nexport LEAN_PATH="+shlex.quote(str(fixed))+"\nexec "+
            shlex.join([str(sdk/"lean"),"--run",str(d/"Main.lean")])+' "$@"\n');wrapper.chmod(0o700)
        suite=subprocess.check_output(["git","show","2038804be:lean/tests/cases/61-cli-program-roles.sh"],cwd=REPO,text=True)
        subprocess.run(["sh","-eu"],env={**env(fixed),"PATCHELF_BIN":str(wrapper)},cwd=d,input=suite,text=True,check=True)
        py=suite.split("python3 - <<'PY'\n")[1].split("\nPY")[0]
        pre=py[:py.index("with tempfile.TemporaryDirectory() as tmp:")].replace("os.environ['PATCHELF_BIN']","''")
        body=py[py.index("    # The section's entries end at DT_NULL."):py.index("        for query,stdout in")]
        material=pre+"with tempfile.TemporaryDirectory() as tmp:\n    root=Path(tmp); src=root/'input'; out=root/'output'\n"+body+"        (store / ('tail'+str(tail))).write_bytes(changed)\n"
        exec(compile(material,"selected case61 DSO portion","exec"),{"store":d})
        x=d/"tail0";b=bytearray(x.read_bytes());b[-512]=0x6d;b[-1]=0xab;(d/"marked").write_bytes(b)
        def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
        def live(f):return json.loads(subprocess.check_output([sys.executable,"-IS",HERE/"live.py",f],text=True))
        log={"full_case61":"pass","selected_source":sha(x),"compatibility_sha":sha(d/"Compatible.olean")}
        for file in ["tail-1","tail0","tail1","tail15","tail16","marked"]:
            f=d/file;row={"source":sha(f),"size":f.stat().st_size}
            if file=="marked":row["source_observations"]=live(f)
            for label,lib in [("selected",base),("corrected",fixed)]:
                target=d/(file+label);target.write_bytes(b"sentinel");target.chmod(0o640)
                q=invoke(lib,"Main.lean","--print-rpath","--set-rpath","/x","--output",target.name,file)
                z=dict(rc=q.returncode,stdout=q.stdout,stderr=q.stderr,sha=sha(target),size=target.stat().st_size)
                assert q.returncode==int(file=="tail-1")
                if not q.returncode:
                    z["load"]=live(target)
                    marks=[109,171] if file=="marked" and label=="corrected" else [0,0]
                    assert z["load"]==[47,["/x"],*marks]
                row[label]=z
            log[file]=row
        for label,lib in [("selected",base),("corrected",fixed)]:
            z=invoke(lib,HERE/"Observe.lean","marked","markedselected",label+".file")
            if z.returncode:raise RuntimeError(z.stderr)
            log[label+"_restore"]=z.stdout.strip()
        r=d/"changed-va";b=bytearray((d/"marked").read_bytes());row=64+56
        assert struct.unpack_from("<II",b,row)==(1,6)
        struct.pack_into("<Q",b,row+16,struct.unpack_from("<Q",b,row+16)[0]+65536);r.write_bytes(b)
        z=invoke(fixed,HERE/"Observe.lean",r.name,"markedselected","none")
        assert z.returncode==1 and "emitted ELF extends past its file-backed data" in z.stderr
        log["different_original_va"]=z.stderr.strip()
        if (HERE/"control.json").is_file():assert log==json.loads((HERE/"control.json").read_text())
        s=json.dumps(log,indent=2)+"\n"
        if a.report:a.report.write_text(s)
        else:print(s,end="")
if __name__=="__main__":main()
