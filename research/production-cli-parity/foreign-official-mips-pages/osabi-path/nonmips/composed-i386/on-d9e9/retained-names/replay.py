"""Compare the staged and final i386 publishers without compiling a native editor."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from fixtures import make

HERE = Path(__file__).resolve().parent
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def invoke(lean, lib, cwd, *args):
    return subprocess.run([lean, *args], cwd=cwd, env=dict(os.environ, LEAN_PATH=str(lib)),
                          capture_output=True, text=True)

def main():
    ap = argparse.ArgumentParser()
    for name in ("lean", "original-lib", "corrected-lib"):
        ap.add_argument("--" + name, required=True, type=Path)
    ap.add_argument("--generalized", action="store_true",
                    help="Use the single-pass nine-tag reader and compare its output with 7a63.")
    ap.add_argument("--record", action="store_true")
    args = ap.parse_args()
    lean = args.lean.resolve()
    old, new = args.original_lib.resolve(), args.corrected_lib.resolve()
    src = subprocess.check_output(["git","-C",HERE,"show","2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"])
    readings = {}
    with tempfile.TemporaryDirectory() as td:
        w = Path(td)
        (w/"Driver.lean").write_text("import Patchelf.Main\n")
        shutil.copyfile(HERE/("shared/Audit.lean" if args.generalized else "Audit.lean"), w/"Audit.lean")
        for tag in (14,0x6ffffefb,0x7ffffffd):
            for origin in (7,8):
                bs = make(src,tag,origin)
                file, out = w/"src", w/"out"
                file.write_bytes(bs)
                invoke(lean,new,w,"--run","Audit.lean","src",str(tag),"empty").check_returncode()
                for name,lib in [("8cc",old),("7a63",new)]:
                    out.write_bytes(b"sentinel")
                    cmd = invoke(lean,lib,w,"--run","Driver.lean","--set-os-abi","linux","--force-rpath",
                                 "--set-rpath",".6","--output","out","src")
                    refuses = origin==7 and (tag==14 or name=="7a63")
                    assert cmd.returncode == int(refuses), (name,tag,origin,cmd.stderr)
                    assert out.read_bytes() == (b"sentinel" if refuses else bs[:7]+b"\x03"+bs[8:])
                    assert file.read_bytes() == bs and not cmd.stdout
                    if not refuses:
                        invoke(lean,new,w,"--run","Audit.lean","out",str(tag),
                               "changed" if origin==7 else "empty").check_returncode()
                    readings[f"{name}/{tag}/{origin}"] = {
                        "source":digest(file),"output":digest(out),"status":cmd.returncode,
                        "stderr":cmd.stderr,"linked_main_dso":None if refuses else
                            [[],[3],[3]] if origin==7 else [[],[],[]]}
        # Source-only invalid offset at the declared pool end discriminates diagnostics.
        bad = bytearray(make(src, 0x7ffffffd, 8))
        size, = struct.unpack_from("<I", bad, 0x544+11*8+4)
        struct.pack_into("<I", bad, 0x544+24*8+4, size)
        (w/"invalid").write_bytes(bad)
        (w/"out").write_bytes(b"sentinel")
        err = invoke(lean,new,w,"--run","Driver.lean","--set-os-abi","linux","--force-rpath",
                     "--set-rpath",".6","--output","out","invalid")
        why = "invalid dynamic string" if args.generalized else "invalid retained dynamic string"
        assert err.returncode == 1 and err.stderr == "patchelf: " + why + "\n"
        assert not err.stdout and (w/"out").read_bytes() == b"sentinel"
        # Prior ordinary i386 controls: both builds still match the earlier guarded outputs.
        sys.path.insert(0, str(HERE.parent))
        from cases import sources, operations, run, sections
        sources(w)
        previous = json.loads((HERE.parent.parent/"results.json").read_bytes())["guarded"]
        stdout,stderr=sections(previous["stdout"]),sections(previous["stderr"])
        for label,argv,source in operations():
            code,printed,err,output = run(lean,new,w,argv,source)
            assert (printed+f"STATUS {code}\n",err,output)==(stdout[label],stderr[label],previous["outputs"][label])
    receipt=HERE/"results.json"
    if args.record and args.generalized: raise ValueError("Generalized runs compare with the original golden receipt")
    if args.record: receipt.write_text(json.dumps(readings,indent=2)+"\n")
    else: assert json.loads(receipt.read_bytes())==readings
    print("12 grouped comparisons, 6 original and 8 successful output role observations, 13 prior controls passed.")

if __name__=="__main__":
    main()
