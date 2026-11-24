"""Check failure text without modifying the selected Lean embedding primitive."""
from pathlib import Path
import json, os, subprocess
w=Path.cwd()
targets={"upstream":w/"upstream/patchelf","selected":w/"selected",
         "path-only":w/"target-native","cli-only-writer":w/"editor/.lake/build/bin/patchelf"}
env={k:v for k,v in os.environ.items() if k not in ("PATCHELF_DEBUG","LD_PRELOAD","LD_LIBRARY_PATH")}
env["LC_ALL"]="C"
entries={}
for phase in ("open","write"):
    entries[phase]={}
    for name,basename in (("text",b"destination"),("raw",b"destination-\xff")):
        dest=os.fsencode(w)+b"/"+basename
        if phase=="open": dest+=b"/missing/out"
        else:
            if os.path.lexists(dest): os.unlink(dest)
            os.symlink("/dev/full",dest)
        out={}
        for label,tool in targets.items():
            result=subprocess.run([tool,b"--set-os-abi",b"Linux",b"--output",dest,w/"normal.so"],
                                  env=env,capture_output=True)
            assert result.returncode==1 and not result.stdout
            out[label]=result.stderr.decode("utf8","backslashreplace").replace(str(w),"$WORK")
        assert out["upstream"]==out["cli-only-writer"] and out["upstream"].startswith("patchelf: "+phase+": ")
        assert out["selected"]==out["path-only"]
        assert (out["upstream"]==out["path-only"])==(name=="raw")
        entries[phase][name]=out
(workfile:=w/"writer-results.json").write_text(json.dumps(entries,indent=2))
