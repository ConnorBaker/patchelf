"""Verify a captured invocation of auditwheel's importer action with both files moved."""
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

repo, editor, proofs = (Path(x).resolve() for x in sys.argv[1:])
wheel = runpy.run_path(str(repo / "research/compact-editor/version-interface/source-domain/wheels.py"))
probe = repo / "research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/name-ae6211e82/auditwheel/Probe.lean"
with TemporaryDirectory(prefix="patchelf-window-importer-") as tmp:
    w = Path(tmp)
    f, donor = wheel["make"](w, False, True)
    tools = w / "tools"
    tools.mkdir()
    shim = tools / "patchelf"
    shim.write_text('#!/bin/sh\nset -eu\nif [ "$1" = --replace-needed ]; then\n for f do :; done\n cp -- "$f" "$ORIGINAL"\n printf "%s\\n" "$@" > "$ARGS"\nfi\nexec "$EDITOR" "$@"\n')
    shim.chmod(0o755)
    original = w / "original"
    args = w / "args"
    subprocess.run([sys.executable, "-m", "auditwheel", "repair", "--plat", "manylinux_2_39_" + os.uname().machine, "-w", w/"dist", f], env=os.environ|dict(PATH=str(tools)+":"+os.defpath, EDITOR=str(editor), ARGS=str(args), ORIGINAL=str(original)), check=True, capture_output=True)
    replace, old, new, force, setpath, path, file = args.read_text().splitlines()
    assert (replace, force, setpath) == ("--replace-needed", "--force-rpath", "--set-rpath")
    assert original.read_bytes() == (w/"engine.so").read_bytes()
    mid, site = w/"mid.so", w/"moved"
    subprocess.run([editor, force,setpath,path,"--output",mid,original],check=True)
    with ZipFile(next((w/"dist").glob("*.whl"))) as z:
        z.extractall(site)
    final = site/"relocprobe/engine.so"
    args.write_text("\n".join(map(str,[original,mid,final,file,old,new,path])))
    result = subprocess.check_output(["lake","env","lean","-DwarningAsError=true",probe],cwd=proofs,env=os.environ|dict(WHEEL_PROOF_ARGS=str(args)),text=True)
    assert result.strip() == "2 first writes; 2 second writes; both files match"
    donor.rename(w/"withdrawn")
    assert wheel["BASE"]["load"](site).stdout == "73\n"
    provider = site/"relocprobe.libs"/new
    provider.rename(w/"withdrawn-graft")
    missing = wheel["BASE"]["load"](site)
    assert missing.returncode and new in missing.stderr
    print(result.strip(), "relocated=73", "provider-withdrawn="+str(missing.returncode))
    for role,p in (("original",original),("mid",mid),("published",final)):
        print(role,hashlib.sha256(p.read_bytes()).hexdigest())
