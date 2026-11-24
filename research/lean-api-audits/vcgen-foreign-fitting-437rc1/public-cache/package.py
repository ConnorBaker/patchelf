import hashlib
import importlib.util
import json
import os
import pathlib
import shutil
import subprocess
import sys

work, editor, pinned, rc = map(pathlib.Path, sys.argv[1:])
work.mkdir()
original = work/"build-prefix"
original.mkdir()
dep = original/"lib"
dep.mkdir()
test = importlib.util.spec_from_file_location("notes", editor / "tests" / "resolution_note.py")
notes = importlib.util.module_from_spec(test)
test.loader.exec_module(notes)
def run(cmd, data=None, debug=False, close=False):
    env = os.environ.copy()
    env.pop("PATCHELF_DEBUG", None)
    if debug:
        env["PATCHELF_DEBUG"] = "1"
    hide = (lambda: os.close(2)) if close else None
    return subprocess.run(list(map(str, cmd)), input=data, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, env=env, preexec_fn=hide)
def must(command, data=None):
    p = run(command, data)
    assert p.returncode == 0, p.stderr
    return p.stdout
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
lib = dep / "libvc-provider.so"
must(["cc","-x","c","-fPIC","-shared","-nostdlib","-Wl,-soname,"+lib.name,"-o",lib,"-"], "int package_version(void) {return 71;}")
main = original/"main"
must(["cc","-x","c","-","-x","none",lib,"-Wl,-rpath,$ORIGIN/lib","-o",main], notes.MAIN)
assert must([main]) == "provider 71\n"
installed = work/"relocated-prefix"
original.rename(installed)
main = installed/"main"
lib = installed/"lib"/lib.name
alone = installed/"no-needed.so"
must(["cc","-x","c","-fPIC","-shared","-nostdlib","-o",alone,"-"], "int value(void){return 71;}")
receipts={}
for version, binary in [("pin",pinned),("rc",rc)]:
    image=installed/("subject-"+version)
    shutil.copyfile(main,image); image.chmod(0o755)
    assert must([image]) == "provider 71\n"
    setCache = [binary,"--build-resolution-cache",image]
    must(setCache)
    out=must([image]).splitlines()
    assert out[-1] == 'provider 71' and len(out) == 2 and out[0].startswith("cache ")
    desc=bytes.fromhex(out[0][6:])
    assert lib.name.encode()+b"\x00?$ORIGIN/lib\x00" in desc
    current=sha(image)
    checks = {}
    for debug in (False,True):
        os.utime(image,ns=(10**9,10**9))
        p=run(setCache,debug=debug)
        assert p.returncode == 0 and not p.stdout
        assert ("resolution cache already up to date" in p.stderr) == debug
        assert sha(image) == current and image.stat().st_mtime_ns == 10**9
        checks[str(debug)]=p.stderr.replace(str(image),"<file>")
    warning=installed/("warning-"+version)
    shutil.copyfile(alone,warning)
    os.utime(warning, ns=(10**9,10**9))
    p=run([binary,"--build-resolution-cache",warning])
    failedStderr=run([binary,"--build-resolution-cache",warning],close=True)
    assert p.returncode == failedStderr.returncode == 0
    assert p.stderr == "warning: --build-resolution-cache: no DT_NEEDED entries or run path to resolve; no cache written\n"
    assert not p.stdout and sha(warning)==sha(alone) and warning.stat().st_mtime_ns==10**9
    lib.rename(lib.with_suffix(".away"))
    missing=run([image])
    assert missing.returncode and lib.name in missing.stderr
    lib.with_suffix(".away").rename(lib)
    receipts[version] = dict(binary=sha(binary),file=current,desc=desc.hex(),before_move=71,guest=71,withdrawn=missing.returncode,
                             warning=p.stderr,closed_stderr=failedStderr.returncode, repeat=checks)
assert all(receipts["pin"][k]==receipts["rc"][k] for k in receipts["pin"] if k!="binary")
print(json.dumps(receipts,indent=2))
