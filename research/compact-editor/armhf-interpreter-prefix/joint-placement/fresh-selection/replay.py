"""Reconstruct the real i386 fresh interpreter choice and all-input reference equation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
PARENT = HERE.parents[1].relative_to(ROOT)
BASE = "10298194e63749b5b5d197b87b43b1e38c26295b"
LOWER = ["Editor/" + n for n in ["Header","StringPool","Versions","Section","Dynamic","Interpreter"]]
PROOFS = ["Projection","Placed","Winner","Fresh","Publication","Exact"]
MAIN = [*LOWER,"Editor/Stack","Editor/Output","Editor/SearchPath","Main"]


def original(name):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{BASE}:{name}"])


def materialize(w):
    (w/"Editor").mkdir(parents=True, exist_ok=True)
    for n in MAIN:
        (w/(n+".lean")).write_bytes(original("editor/"+n+".lean"))
    for n in ("Projection", "Placed"):
        (w/(n+".lean")).write_bytes(original(PARENT/"projected"/(n+".lean")))
    for patch in (original(PARENT/"projected/reader.patch"), original(PARENT/"padding/roots.patch"),
                  (HERE/"interpreter.patch").read_bytes()):
        subprocess.run(["patch","-s","-p1"], input=patch, cwd=w, check=True)
    for n in ["Winner","Fresh","Publication","Exact","Sample","Meter"]:
        shutil.copyfile(HERE/(n+".lean"), w/(n+".lean"))


def reference(text):
    old = original("editor/Editor/Interpreter.lean").decode()
    body = old[old.index("private def resizedAt"):old.index("/-- A successful changed-size")]
    body = body.replace("resizedAt", "originalAt").replace("def resize ", "def originalResize ")
    body = body.replace("← resize ", "← originalResize ").replace("def set ", "def originalSet ")
    return text[:text.rindex("end Editor.Interpreter")] + body + (HERE/"reference.proof").read_text() + "end Editor.Interpreter\n"


def run(sdk, w, shared=None):
    env = {**os.environ, "LEAN_PATH": str(w), "PATH": str(sdk)+os.pathsep+os.environ["PATH"]}
    def call(args):
        subprocess.run(args, cwd=w, env=env, check=True)
    def compile_one(n):
        call([sdk/"lean","-DwarningAsError=true","-o",n+".olean",n+".lean"])
    materialize(w)
    modules = list(PROOFS)
    if shared:
        shutil.copyfile(shared, w/"Installed.lean")
        call(["patch","-s","-p1","-i",HERE/"shared.patch"])
        modules.insert(2,"Installed")
    for n in [*LOWER,*modules,"Sample"]:
        compile_one(n)
    call([sdk/"leanchecker","--fresh","Exact"])
    def lines(n):
        return len((w/(n+".lean")).read_bytes().splitlines())
    costs = {"original_main":sum(len(original("editor/"+n+".lean").splitlines()) for n in MAIN),
             "trial_main":sum(map(lines,MAIN)), "main_plus_offer_and_exact":sum(map(lines,[*MAIN,*modules])),
             "proof_modules":{n:lines(n) for n in modules}}
    print(json.dumps(costs, sort_keys=True), flush=True)
    fx = "tests/no-rpath-prebuild/no-rpath-"
    i, a = w/"i386", w/"armhf"
    i.write_bytes(original(fx+"i386")); a.write_bytes(original(fx+"armhf"))
    note = bytearray(i.read_bytes()); note[327:335] = bytes(8)
    variant = w/"zero-note"; variant.write_bytes(note)
    for file, text, mode in [(i,"/lib/ld-linux-aarch64.so.1","exact"),
                              (i,"/lib/ld-linux-aarch64.so.2","exact"),
                              (a,"/lib/ld-linux-aarch64.so.1","any"),
                              (variant,"/lib/ld-linux-aarch64.so.1","any"),
                              (i,"/lib/ld-linux.so.2","reject")]:
        dst = w/(file.name+"-"+mode+"-"+text.rsplit("/",1)[-1])
        call([sdk/"lean","--run","Sample.lean",file,text,mode,dst])
        if file == i and mode == "exact":
            expected = {"/lib/ld-linux-aarch64.so.1":"c144b3d3151427f1ca85397bbd8f772b7f5733d31797d1161cfe9ecbe87c6025",
                        "/lib/ld-linux-aarch64.so.2":"df55b918a75c471b31e4d84e7d9b24f560fb6f00d63eab1c27052e9a9e28b627"}
            assert hashlib.sha256(dst.read_bytes()).hexdigest() == expected[text]
    core = w/"Editor/Interpreter.lean"
    core.write_text(reference(core.read_text()))
    compile_one("Editor/Interpreter")
    call([sdk/"leanchecker","--fresh","Editor.Interpreter"])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
    p.add_argument("--installed", type=Path, help="rebind using the shared Installed.lean slice proof")
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-fresh-selection-") as temp:
        run(args.sdk.resolve(), Path(temp), args.installed.resolve() if args.installed else None)
