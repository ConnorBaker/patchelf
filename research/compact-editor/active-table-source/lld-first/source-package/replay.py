"""Run the registered in-place file constructor on a moved private-provider package."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"rename-package"))
from compare import NEW, OLD, REQUESTED, SONAME, needs, prepare, run

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def suite(w, editor):
    native = editor/".lake/build/bin/patchelf"
    previous = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
    occurrence = "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"
    assert sha(native) in (previous, occurrence)
    sdk = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=editor/"proofs",text=True).strip()
    env = os.environ|{"LEAN_PATH":sdk}
    cases = {}
    for case, oldpath in (("equal",OLD),("padded",OLD+":"+"$ORIGIN/../unused-prefix-for-relocation")):
        source = w/"versioned/existing/vexe-lld"
        if case == "padded":
            source = w/"padded-vexe"
            run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
                "-Wl,-rpath,"+oldpath,"app.c","-Llibraries/lib","-l:"+SONAME,"-o","vexe-lld",cwd=w)
            (w/"vexe-lld").rename(source)
        root = w/f"{native.stat().st_ino}-{case}"
        for sub in ("bin","lib","old"): (root/sub).mkdir(parents=True,exist_ok=True)
        shutil.copy2(w/"libraries/old"/SONAME, root/"old"/SONAME)
        shutil.copy2(w/NEW,root/"lib"/NEW)
        file = root/"bin"/"app"
        shutil.copy2(source,file)
        assert run(file).stdout==b"42 31"
        args = ["--replace-needed",SONAME,NEW,"--force-rpath","--set-rpath",REQUESTED,file]
        predicted = root/"forecast"
        (w/"argv").write_text("\n".join([str(source),str(predicted),*map(str,args)]))
        check = subprocess.run(["lean","-DwarningAsError=true",here/"FileClient.lean"],cwd=w,env=env,capture_output=True,text=True)
        if check.returncode: raise RuntimeError(check.stdout+check.stderr)
        # The prediction is fully constructed before the original file is edited.
        result = run(native,*args,check=False)
        row = {"source":sha(source),"status":result.returncode,"cli_error":result.stderr.decode().strip(),
               "source_trace":check.stdout.splitlines(),"forecast":predicted.exists()}
        assert predicted.exists() == (sha(native) == occurrence)
        if not predicted.exists():
            assert result.stderr == b"patchelf: invalid version record count\n" and result.returncode == 1
            assert check.stdout.splitlines() == ["name assignment refused invalid version record count","first refused"]
        if predicted.exists():
            assert result.returncode==0 and predicted.read_bytes()==file.read_bytes()
            mid = root/"bin/mid"
            shutil.copy2(source,mid)
            run(native,"--force-rpath","--set-rpath",REQUESTED,mid)
            assert Path(str(predicted)+".mid").read_bytes()==mid.read_bytes()
            pending = run(mid,check=False)
            assert pending.returncode==127 and SONAME.encode() in pending.stderr
            row.update(mid=sha(mid),intermediate_status=pending.returncode)
        if result.returncode==0:
            before=needs(source)
            after=needs(file)
            assert [SONAME,["PREFIX_1.0"]] in before["vn_file_and_versions"]
            assert [NEW,["PREFIX_1.0"]] in after["vn_file_and_versions"] and NEW in after["needed"] and SONAME not in after["needed"]
            assert "(RPATH)" in run("readelf","-dW",file).stdout.decode()
            renamed=root.with_name(root.name+"-moved"); root.rename(renamed)
            exe=renamed/"bin/app"
            assert run(exe).stdout==b"42 79"
            (renamed/"lib"/NEW).unlink()
            gone=run(exe,check=False)
            assert gone.returncode==127 and NEW.encode() in gone.stderr
            row.update(output=sha(exe),withdrawal=gone.returncode)
        else:
            assert file.read_bytes()==source.read_bytes()
        cases[case]=row
    return {"native":sha(native),"wheel_interface":sha(editor/"proofs/.lake/build/lib/lean/WheelFile.olean"),
            "version_interface":sha(editor/".lake/build/lib/lean/Editor/Versions.olean"),"cases":cases}

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("editors",nargs="+",type=Path);a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-lld-wheel-") as tmp:
        w=Path(tmp)
        prepare(w)
        for e in a.editors:
            print(json.dumps(suite(w,e.resolve()),sort_keys=True),flush=True)
