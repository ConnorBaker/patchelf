"""Replay the fixed-width FLAGS_1 comparison on GNU AArch64 with Lean 4.36.0-rc2."""
from argparse import ArgumentParser
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
RELEASE = "dddfd3e8ff7a36963247fffe8920ee9b97792136"
UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
QUERY = "d887daadb647ba93b2ca566b1dfc38f9d952cfbf"
COMPACT = Path("research/compact-editor")
PUB = COMPACT/"shared-path-inventory/fitting-private/acquisition/publication"
QUERIES = PUB/"query-locality"
FRAME = COMPACT/"shared-path-inventory/no-clobber/owner-move/source-proof/Frame.lean"
CHECK = COMPACT/"shared-path-inventory/no-clobber/qualified/shared/nodeflib/check.py"

def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)

def source(rev, path):
    return run("git","-C",ROOT,"show",f"{rev}:{path}",capture_output=True).stdout

def patch(stage, payload):
    run("patch","--fuzz=0","-s","-p1",cwd=stage,input=payload)

def digest(path, expected):
    assert sha256(path.read_bytes()).hexdigest() == expected, path

def comparison(work, trim_frame):
    archive = run("git","-C",ROOT,"archive",RELEASE,"editor",CHECK,
                  COMPACT/"package-options/flag-fixtures.py",capture_output=True)
    run("tar","-x","-C",work,input=archive.stdout)
    editor = work/"editor"
    upstream = work/"upstream"
    upstream.mkdir()
    for name in ["patchelf.cc","patchelf.h","elf.h"]:
        (upstream/name).write_bytes(source(UPSTREAM,"src/"+name))
    run("c++","-std=c++17","-O0","-D_FILE_OFFSET_BITS=64","patchelf.cc","-o","cpp",cwd=upstream)
    cpp = upstream/"cpp"
    digest(cpp,"682e33583613a72c85cf86cc93085e74efaaead32d197d919364a08b5c7d917a")
    native = editor/".lake/build/bin/patchelf"
    run("lake","build","patchelf",cwd=editor)
    selected = work/"selected"
    shutil.copy2(native, selected)
    digest(selected,"a6708e5387e4040dd034ac4eded25a188ef666ab1f521330b5ebb0cfc69aad19")
    patch(work,(HERE/"direct.patch").read_bytes())
    run(editor/"proofs/check",cwd=editor)

    # Apply only the ordinary reader portion of the existing RUNPATH comparison.
    for name in ("reader","demand","projected","decoded"):
        payload = source(QUERY,QUERIES/(name+".patch"))
        if name == "demand":
            patch(editor,payload)
        else:
            blocks = re.split(br"(?=^--- )",payload,flags=re.M)
            patch(work,b"".join(b for b in blocks if b.startswith(b"--- a/editor/")))
    run("lake","build","patchelf",cwd=editor)
    digest(native,"9a74fb8b52dbb783b494a51681d6d1da08a76f60fce6cb95ab6faf3660d24212")
    # Reuse the two Frame lemmas in a proof-only Lake target without adding
    # Batteries to the root editor's dependency manifest.
    frame = source(QUERY,FRAME)
    for name in [b"grows",b"readWrite"]:
        frame = frame.replace(b"private theorem "+name+b" ",b"theorem "+name+b" ")
    if trim_frame:
        frame = frame.split(b"private theorem sameByte")[0].rstrip()+b"\nend OldStorage\n"
    (editor/"Editor/FlagFrame.lean").write_bytes(frame)
    view = source(QUERY,PUB/"object-frame/marker/View.lean").splitlines(keepends=True)
    (editor/"Editor/FlagView.lean").write_bytes(b"import Editor.FlagFrame\nopen Editor Header OldStorage\n"+b"".join(view[4:]))
    forecast = (HERE/"Forecast.lean").read_bytes().replace(b"import View\n",b"import Editor.FlagView\n")
    (editor/"Editor/FlagForecast.lean").write_bytes(forecast)
    patch(work,(HERE/"joined.patch").read_bytes())
    run(editor/"proofs/check",cwd=editor)
    digest(native,"9a74fb8b52dbb783b494a51681d6d1da08a76f60fce6cb95ab6faf3660d24212")

    exercise = runpy.run_path(work/CHECK)["exercise"]
    matrices = []
    for tool in (selected,native):
        with TemporaryDirectory(dir=work) as stage:
            kit = Path(stage)
            text = StringIO()
            with redirect_stdout(text):
                exercise(cpp,tool,kit)
            matrices.append(text.getvalue())
            if tool == native:
                refused = {"nodeflib-0.so": "does not enable the effective last FLAGS_1",
                           "four/watch1": "flag changes a retained reader"}
                for name in ["nodeflib-None.so","nodeflib-2048.so",
                             "four/ilp32EL","four/ilp32EB","four/lp64EL","four/lp64EB",*refused]:
                    src, out = kit/name, kit/"published.so"
                    args = ["--no-clobber-old-sections","--no-default-lib","--output",out,src]
                    if name in refused:
                        out.write_bytes(b"prior")
                        issue = subprocess.run([native,*args],capture_output=True,text=True)
                        assert issue.returncode and refused[name] in issue.stderr and out.read_bytes() == b"prior"
                        run(cpp,*args)
                    else:
                        run(native,*args)
                    env = dict(os.environ,LEAN_PATH=str(editor/".lake/build/lib/lean"))
                    result = run("lean","--run",HERE/"Probe.lean",src,out,env=env,capture_output=True,text=True)
                    print(name,result.stdout.strip())
    assert matrices[0] == matrices[1] and len(matrices[0].splitlines()) == 34
    print(matrices[0],end="")

if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--trim-frame",action="store_true",help="retain only the two byte lemmas this client imports")
    with TemporaryDirectory(prefix="patchelf-flags-forecast-") as temp:
        comparison(Path(temp),parser.parse_args().trim_frame)
