"""Build the public executable with the independently usable shared library in both orders."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory, TemporaryFile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
BASE = "c653274db5ad91c123de0bff535945066ad2c82b"
GOOD = "5d9fc6f49bd842b539f0569b330b86af32806cca57ff6b5d76a4f60e1424f523"
LIB = "Editor:shared"
EXE = "patchelf"
orders = {"library-first": [[LIB,EXE]], "command-first": [[EXE,LIB]],
          "library-then-command": [[LIB],[EXE]], "command-then-library": [[EXE],[LIB],[EXE]]}
raw = runpy.run_path(str(HERE.parent / "replay.py"))

def consumer(native,root):
    package = os.fsencode(root/"package")
    app = raw["package"](package)
    payload = raw["ORIGIN"] + raw["RAW"]
    response = root/"operand"
    response.write_bytes(payload)
    observations=[]
    for operand in [payload,b"@"+os.fsencode(response)]:
        dest = package + b"/edited" + str(len(observations)).encode()
        raw["run"](native,"--set-rpath",operand,"--output",dest,app)
        spelling = raw["run"](native,"--print-rpath",dest).removesuffix(b"\n")
        actual = subprocess.run([dest],capture_output=True,env=raw["env"])
        assert actual.stdout == actual.stderr == b"" and actual.returncode in (37,53)
        observations.append((spelling.hex(),actual.returncode))
    moved = package + b"-moved"
    os.rename(package,moved)
    paths = [moved+b"/edited0",moved+b"/edited1"]
    def call(path):
        return subprocess.run([path],capture_output=True,env=raw["env"]).returncode
    assert [call(path) for path in paths] == [r for _,r in observations]
    os.unlink(os.path.join(moved,raw["RAW"],raw["LIB"]))
    withdrawn = [call(path) for path in paths]
    assert withdrawn == [127 if r == 37 else 53 for _,r in observations]
    return observations,withdrawn,payload

def run(variant, order):
    with TemporaryDirectory(prefix="patchelf-lake-order.") as tmp, TemporaryFile() as archive:
        root = Path(tmp)
        subprocess.run(["git","archive",BASE,"editor"],cwd=REPO,check=True,stdout=archive)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tree:
            tree.extractall(root,filter="data")
        if variant == "package":
            subprocess.run(["git","apply",str(HERE/"package.patch")],cwd=root,check=True)
        editor = root/"editor"
        arguments = orders[order]
        for targets in arguments:
            subprocess.run(["lake","build",*targets],cwd=editor,check=True,stdout=subprocess.DEVNULL)
        native = editor/".lake/build/bin/patchelf"
        digest = hashlib.sha256(native.read_bytes()).hexdigest()
        unresolved = subprocess.check_output(["nm","-u",editor/".lake/build/ir/Main.c.o.export"],text=True)
        entry = "editor_run_bytes" if " U editor_run_bytes" in unresolved else "lean_run_main"
        observations,withdrawn,payload = consumer(native,root)
        if variant == "package":
            assert digest == GOOD and entry == "editor_run_bytes" and observations == [(payload.hex(),37)]*2
        print(json.dumps(dict(variant=variant,order=order,commands=arguments,native=digest,
                              compiled_main=entry,argv_and_response=observations,raw_provider_withdrawn=withdrawn)))

if __name__ == "__main__":
    run(sys.argv[1],sys.argv[2])
