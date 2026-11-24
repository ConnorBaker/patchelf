"""Rebuild the two research edits and check the equations. Pass the pinned SDK bin directory."""
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
revision = "49fcd39bf"
sdk = Path(sys.argv[1]).resolve()
env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}")
names = ["linkageWords", "mipsGOT", "relocations", "operands", "relativeReads", "itaniumUnwind",
         "relocationReads", "memorySupport"]


def old_def(s, name):
    # These eight contiguous definitions contain no empty line. Keep diagnostics exactly as written.
    start = re.search(rf"^(?:private )?def (?:Image\.)?{name} ", s, re.M).start()
    body = s[start:s.index("\n\n", start)]
    renames = {n: "prior" + n[0].upper() + n[1:] for n in names}
    return "".join(piece if i % 2 else re.sub(r"\b(" + "|".join(names) + r")\b",
                   lambda m: renames[m[1]], piece)
                   for i, piece in enumerate(re.split(r'("[^"]*")', body)))


def size(editor):
    pending, files = ["Main"], {}
    while pending:
        module = pending.pop()
        if module in files:
            continue
        source = (editor / (module.replace(".", "/") + ".lean")).read_text()
        files[module] = source
        pending.extend(re.findall(r"^import (Editor\.[\w.]+)", source, re.M))
    rel = re.search(r"^private def Image\.relocations .*?(?=\n\n)", files["Editor.Dynamic"], re.M|re.S)[0]
    return len(files), sum(len(s.splitlines()) for s in files.values()), len(rel.splitlines())


with tempfile.TemporaryDirectory(prefix="lean-role-reader-") as tmp:
    base = Path(tmp)
    src = subprocess.check_output(["git", "-C", repo, "archive", revision, "editor"])
    with tarfile.open(fileobj=io.BytesIO(src)) as archive:
        archive.extractall(base, filter="data")
    editor = base / "editor"
    module = editor / "Editor/Dynamic.lean"
    old = module.read_text()
    print("original modules / lines / Image.relocations:", *size(editor), flush=True)
    for patch, audit in [("origin", "OriginAudit"), ("support", "SupportAudit")]:
        subprocess.run(["patch", "-p1", "--fuzz=0", "-i", here/f"{patch}.patch"], cwd=base, check=True)
        subprocess.run([sdk/"lake", "build", "+Main:olean"], cwd=editor, env=env, check=True)
        print(patch, *size(editor), flush=True)
        extra = ""
        if patch == "origin":
            extra = "\n\n".join(old_def(old, n) for n in names) + "\n"
        extra += (here/("equations.lean.inc" if patch == "origin" else "updates.lean.inc")).read_text()
        proof = module.read_text().replace("def protectedMemory ", extra + "\ndef protectedMemory ", 1)
        (editor/f"{audit}.lean").write_text(proof)
        lib = editor / ".lake/build/lib/lean"
        local = dict(env, LEAN_PATH=str(lib))
        subprocess.run([sdk/"lean", "-o", lib/f"{audit}.olean", f"{audit}.lean"], cwd=editor, env=local, check=True)
        subprocess.run([sdk/"leanchecker", audit], cwd=editor, env=local, check=True)
