"""Check the projected export and bounded original-root path on a built callback candidate."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
suite = runpy.run_path(str(HERE.parent / "binding-reuse/fixtures.py"))
root, compare = suite["v"]["ROOT"], suite["v"]["compare"]


def run(editor, work):
    lib = Path(".lake/build/lib/lean")
    env = dict(os.environ, PATH=f"{compare.SDK}:{os.defpath}", LEAN_PATH=os.pathsep.join(map(str,
        [work, editor/lib, editor/"proofs"/lib, editor/"proofs/.lake/packages/batteries"/lib])))
    exe = editor / ".lake/build/bin/patchelf"
    suite["files"](work,exe)
    (work/"request").write_text(suite["h"]["REQUEST"])
    for f in [compare.ELECTION,compare.MODEL,compare.READER,
              root/"research/denotation/first-runpath/contract/Definition.lean",
              HERE.parent/"binding-reuse/Export.lean",HERE.parent/"binding-reuse/Equivalence.lean",*HERE.glob("*.lean")]:
        shutil.copyfile(f,work/f.name)
    # The historical command main collides with the editor Main imported by Window.
    path = work/"Definition.lean"
    original = path.read_bytes()
    entry = b"def main (args : List String)"
    assert original.count(entry) == 1
    path.write_bytes(original.replace(entry,b"def FirstPathDefinition.comparisonMain (args : List String)"))
    record = json.loads((HERE.parents[1]/"same-file.json").read_text())
    data = (work/"callback-edited").read_bytes()
    assert hashlib.sha256(data).hexdigest() == record["cases"]["callback"]["sha256"]
    assert struct.unpack_from("<Q",data,68104)[0] == 395
    subprocess.run(["cc","-shared","-fPIC",root/"research/denotation/first-runpath/bounded.c",
                    "-o",work/"bounded.so"],check=True)
    native = {}
    for file,bound in [("without-nul",394),("with-nul",395)]:
        output = bytearray(data)
        struct.pack_into("<Q",output,68104,bound)
        subject = work/file
        subject.write_bytes(output)
        subject.chmod(0o755)
        result = subprocess.run([subject],env={"LD_PRELOAD":str(work/"bounded.so"),
            "ORIGINAL_DYNAMIC_ROOT":str(record["original_table"]),"PATH":os.defpath},capture_output=True,check=True)
        expected = record["request"] if bound == 395 else "<missing bound>"
        assert result.stderr.decode().strip() == f"bounded path [{expected}]" and result.stdout == b"42"
        native[file] = dict(bound=bound,stdout=result.stdout.decode(),path=expected)
    modules = "FiniteNeed PackageBinding ElfInput Definition Export Equivalence Field ExportView RootPath Correspondence Checks RootChecks PlanChecks".split()
    log = {}
    for m in modules:
        result = subprocess.run(["lean","-DwarningAsError=true","-o",m+".olean",m+".lean"],
            cwd=work,env=env,check=True,stdout=subprocess.PIPE,text=True)
        if result.stdout.strip():
            log[m] = result.stdout.strip().splitlines()
    for m in ["Field","ExportView","RootPath","Correspondence"]:
        subprocess.run(["leanchecker",m],cwd=work,env=env,check=True)
    return dict(callback_native=hashlib.sha256(exe.read_bytes()).hexdigest(),native=native,output=log,
                modules=modules,sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in HERE.glob("*.lean")})


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-root-read-") as d:
        print(json.dumps(run(Path(sys.argv[1]).resolve(),Path(d)),sort_keys=True,indent=2))
