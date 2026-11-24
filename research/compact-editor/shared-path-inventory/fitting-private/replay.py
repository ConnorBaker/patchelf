"""Build the pinned public tools from source in a disposable archive and replay the comparison."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
RELEASES = {
    "mips": ("c0d7877a5661f187bcb211586a6c22effce4566b",
             "2c050f6c34bcb61b1c3c3f21358d8fa55a21be58f6fe2ad09d7f468eac40cd7b"),
    "alpha": ("e3a86ec5a7ad85798370db445837275633602219",
              "1003e2c8e33eec8597e09658ca26dc097b3283d629b5b223c14125d6c7fefba4"),
}
revision, expected = RELEASES[sys.argv[1] if len(sys.argv) > 1 else "alpha"]
with tempfile.TemporaryDirectory(prefix="patchelf-private-runpath-build-") as tmp:
    w = Path(tmp)
    with tempfile.TemporaryFile() as tar:
        subprocess.run(["git", "archive", revision, "editor"], cwd=REPO, stdout=tar, check=True)
        tar.seek(0)
        subprocess.run(["tar", "-xf", "-"], stdin=tar, cwd=w, check=True)
    editor = w / "editor"
    native = editor / ".lake/build/bin/patchelf"
    subprocess.run(["lake", "build", "patchelf"], cwd=editor, check=True)
    assert hashlib.sha256(native.read_bytes()).hexdigest() == expected
    shutil.copy2(native, w / "selected")
    shutil.copyfile(HERE/"Incompatible.lean",w/"Incompatible.lean")
    env = dict(os.environ, LEAN_PATH=str(w)+os.pathsep+str(editor/".lake/build/lib/lean"))
    axioms = subprocess.check_output(["lean","-DwarningAsError=true","-o","Incompatible.olean","Incompatible.lean"],
                                    cwd=w,env=env,text=True).strip()
    assert axioms == "'fixedIndexConflict' depends on axioms: [propext, Classical.choice, Quot.sound]"
    subprocess.run(["leanchecker","--fresh","Incompatible"],cwd=w,env=env,check=True)
    subprocess.run(["git", "apply", HERE / "local-filter.patch"], cwd=w, check=True)
    subprocess.run(["lake", "build", "patchelf"], cwd=editor, check=True)
    for file in ["elf.h", "patchelf.h", "patchelf.cc"]:
        (w/file).write_bytes(subprocess.check_output(["git", "show", UPSTREAM+":src/"+file], cwd=REPO))
    subprocess.run(["c++", "-std=c++17", "-O0", "-D_FILE_OFFSET_BITS=64", "patchelf.cc", "-o", "upstream"], cwd=w, check=True)
    subprocess.run([sys.executable, "-B", HERE/"check.py", w/"upstream", w/"selected", native,
                    editor/".lake/build/lib/lean"], check=True)
