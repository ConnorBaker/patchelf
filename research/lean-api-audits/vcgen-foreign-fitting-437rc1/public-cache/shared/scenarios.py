"""Exercise effects of the elected directory/NEEDED folds and denied file writes."""
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

editor, old, new = map(lambda x: Path(x).resolve(),sys.argv[1:])
test = importlib.util.spec_from_file_location("notes", editor/"tests/resolution_note.py")
notes = importlib.util.module_from_spec(test)
test.loader.exec_module(notes)
env=os.environ.copy()
env.pop("PATCHELF_DEBUG",None)
def run(args, data=None, debug=False):
    return subprocess.run([str(a) for a in args],input=data,text=True,capture_output=True,
                          env=(env|{"PATCHELF_DEBUG":"1"} if debug else env))
def good(args,data=None):
    p=run(args,data); assert p.returncode==0,p.stderr
    return p.stdout
def provider(path,value):
    good(["cc","-fPIC","-shared","-nostdlib","-Wl,-soname,libfold.so.1","-x","c","-","-o",path],
         f"int package_version(void){{return {value};}}")
def source_status(file):
    return file.read_bytes(),file.stat().st_mtime_ns
with tempfile.TemporaryDirectory(prefix="patchelf-directory-fold-") as temp:
    w=Path(temp)
    build=w/"original"; dest=w/"relocated"
    for n in ("first","later","fallback"):
        (build/n).mkdir(parents=True)
    lib="libfold.so.1"
    provider(build/"later"/lib,71)
    provider(build/"fallback"/lib,73)
    path=f"{dest}/first:{dest}/later:$ORIGIN/fallback"
    good(["cc","-x","c","-","-x","none",build/"later"/lib,f"-Wl,-rpath,{path}","-o",build/"app"],notes.MAIN)
    assert good([build/"app"])=="provider 73\n"
    build.rename(dest)
    src=dest/"app"
    for winner in (71,17):
        if winner==17: provider(dest/"first"/lib,17)
        assert good([src])==f"provider {winner}\n"
        pairs=[]
        for tool in (old,new):
            out=dest/"staged"
            shutil.copy2(src,out)
            done=run([tool,"--build-resolution-cache",out])
            assert not done.returncode,done.stderr
            lines=good([out]).splitlines()
            assert len(lines)==2 and lines[-1]==f"provider {winner}" and lines[0][:6]=="cache "
            fields=bytes.fromhex(lines[0][6:]).split(b"\0")
            entries=dict(zip(fields[::2],fields[1::2]))
            actual=entries[lib.encode()].split(b":")
            expected=[b"="+os.fsencode(dest/"later"/lib),b"?$ORIGIN/fallback"]
            if winner==17: expected.insert(0,b"="+os.fsencode(dest/"first"/lib))
            assert actual==expected
            os.utime(out,ns=(10**9,10**9))
            observed=source_status(out)
            for debug in [False,True]:
                repeat=run([tool,"--build-resolution-cache",out],debug=debug)
                assert not repeat.returncode and not repeat.stdout and source_status(out)==observed
                assert ("already up to date" in repeat.stderr)==debug
            pairs.append((done.stdout,done.stderr,observed,lines))
        assert pairs[0]==pairs[1]
    libfile=dest/"first"/lib
    libfile.rename(dest/"absent"); (dest/"later"/lib).unlink(); (dest/"fallback"/lib).unlink()
    assert run([src]).returncode==127
    # Header verification precedes any write; a successful nonempty clear request
    # writes even when the indicated version is absent from the actual GNU input.
    tar=dest/"readonly"
    shutil.copy2(src,tar); tar.chmod(0o444); os.utime(tar,ns=(10**9,10**9))
    original=source_status(tar)
    for action in (["--clear-symbol-version","absent-export"],["--no-default-lib"],
                   ["--no-clobber-old-sections","--no-default-lib"]):
        errors=[run([tool,*action,tar]) for tool in (old,new)]
        assert errors[0].returncode==errors[1].returncode==1
        assert errors[0].stderr==errors[1].stderr and "permission denied" in errors[0].stderr.lower(), [p.stderr for p in errors]
        assert errors[0].stdout==errors[1].stdout=="" and source_status(tar)==original
    print("before relocation 73, second provider 71, competing first provider 17, withdrawal 127")
    print("both exact descriptors, both logging modes, stable bytes/mtime and denied writer matched")
