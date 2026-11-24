"""Compare the actual compound wheel command with two public file invocations."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = Path(sp.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
PIN = "dcf73c108dd5898487b04e2fc040123352aae904"
NATIVE = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def pinned(path, revision=PIN):
    return sp.check_output(["git","-C",REPO,"show",revision+":"+str(path)])

def uses():
    files = sp.check_output(["git","-C",REPO,"ls-tree","-r","--name-only",PIN,"editor/proofs"],text=True)
    rows = {}
    for path in files.splitlines():
        if path.endswith(".lean"):
            mentions = [n for n, line in enumerate(pinned(path).decode().splitlines(), 1)
                        if not line.startswith("open private") and re.search(r"\bfileEdit\b", line)]
            if mentions:
                rows[Path(path).stem] = mentions
    return rows

def compare(binary, tmp):
    assert sha(binary) == NATIVE
    helper = REPO/"research/compact-editor/version-interface/source-domain/provider/subscriber.py"
    assert helper.read_bytes() == pinned(helper.relative_to(REPO), "1f0fad735ab2bab2eaaa2006500b81802f3c2fe9")
    sys.path.insert(0,str(helper.parent))
    from subscriber import owner
    seed = owner(tmp, "watch.so")
    old, new = "librelocanswer.so.1", "librelocanswer-b9b03f23.so.1"
    fixed = 1_000_000_000_000_000_000
    env = {k:v for k,v in os.environ.items() if k != "PATCHELF_DEBUG"}
    def invoke(file, options):
        p = sp.run([binary,*options,file],env=env,capture_output=True)
        actual = sp.check_output([binary,"--print-soname",file],env=env)
        return dict(status=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode(),
                    digest=sha(file),name=actual.decode().rstrip("\n"),originalMtime=file.stat().st_mtime_ns==fixed)
    one, two = tmp/"one.so", tmp/"two.so"
    for path in (one,two):
        shutil.copyfile(seed,path)
        os.utime(path,ns=(fixed,fixed))
    start = ["--print-soname","--set-soname",new]
    end = ["--remove-rpath"]
    combined = invoke(one,start+end)
    first, last = invoke(two,start), invoke(two,end)
    error = "patchelf: changed initialized DYNAMIC object\n"
    assert combined["status"] == last["status"] == 1 and first["status"] == 0
    assert combined["stderr"] == last["stderr"] == error and first["stderr"] == ""
    assert combined["stdout"] == first["stdout"] == old+"\n" and last["stdout"] == ""
    assert combined["digest"] == sha(seed) != last["digest"] == first["digest"]
    assert combined["name"] == old and last["name"] == first["name"] == new
    assert combined["originalMtime"] and not first["originalMtime"] and not last["originalMtime"]
    return dict(editor=PIN,native=NATIVE,argv=start+end,original=sha(seed),compound=combined,
                separate=[first,last],fileEditMentions=uses())

if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-one-publication-") as d:
        result=compare(Path(sys.argv[1]).resolve(), Path(d))
    print(json.dumps(result,indent=2))
