"""Build the length-and-nominal candidate and check the combined libpng source claims."""
from pathlib import Path
import hashlib
import io
import json
import os
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[3]
active = here.parent
package = repo/"research/compact-editor/shared-path-inventory/no-clobber/path-erasure/package"
cached = package/"cached-source"
builder = Path("/nix/store/jbcx062jzh1gv5rjmbri2rcpc9gjrx3n-patchelf-0.19.2/bin/patchelf")
base = "392703b1941fe471ac03553830d08214620cf00a"
sha = lambda b: hashlib.sha256(b).hexdigest()
assert sha(builder.read_bytes()) == "23a72e96fbe9c923bd4832ad3dc3d2f5e7c9e63e9537ad28ca9c7f13aded488b"

def verify(g, native, env):
    transpose = runpy.run_path(str(active/"consumer/replay.py"))["transpose"]
    w, src = g["w"], g["cached"]
    original = src.read_bytes()
    assert sha(original) == "cc60f45325302c0ed0c44a917b5fedea896deafa23f7fc944b2f2238095236dd"
    (w/"initialpath").write_text(g["original"]+"\n")
    for kind in ("nominal", "rounded", "copy"):
        data = transpose(original, kind)
        src.write_bytes(data)
        print("kind", kind, sha(data), flush=True)
        for i,(prefix,provider) in enumerate(((g["glibc"],g["system"]),(g["libdir"],g["first"]))):
            short, final = w/f"short{i}",w/f"end{i}"
            flags = ["--no-clobber-old-sections","--allowed-rpath-prefixes",prefix,"--shrink-rpath"]
            g["run"](native,*flags,"--output",short,src)
            assert g["run"](native,"--print-rpath",short).stdout == (prefix+"\n").encode()
            final.write_bytes(data)
            p = g["run"](native,*flags,"--build-resolution-cache",final,check=False)
            if kind == "nominal":
                assert not p.returncode and not p.stdout and not p.stderr
                obs = g["observe"](final,provider)
                assert len(obs["cache"]) == 1 and obs["pixel"] == "112233ff"
                print(prefix, sha(short.read_bytes()), sha(final.read_bytes()), obs["inflate"], flush=True)
            else:
                assert p.returncode == 1 and not p.stdout and p.stderr and final.read_bytes() == data
                print(prefix, p.stderr.decode().strip(), flush=True)
        (w/"kind").write_text(kind)
        shutil.copyfile(here/"joint.lean",w/"JointCase.lean")
        subprocess.run(["lean","-DwarningAsError=true","JointCase.lean"], cwd=w, env=env, check=True)

with tempfile.TemporaryDirectory(prefix="patchelf-joint-nominal-length-") as tmp:
    stage = Path(tmp)
    archived = subprocess.check_output(["git","-C",repo,"archive",base,"editor"])
    with tarfile.open(fileobj=io.BytesIO(archived)) as tree:
        tree.extractall(stage,filter="data")
    for patch,expected in (
        ("payload/layout.patch","c6254b16b1527583a288a6298a7ca14307ac50e45a24153c684c6ae131934727"),
        ("owner-case/nominal.patch","54b572ed7f327d9d213e5c564ee9bbd5521c2dd0c20e80e905e875fc5c1bd2c0")):
        assert sha((active/patch).read_bytes()) == expected
        subprocess.run(["git","apply",active/patch],cwd=stage,check=True)
    proofs = stage/"editor/proofs"
    battery = proofs/".lake/packages/batteries"
    battery.parent.mkdir(parents=True)
    subprocess.run(["git","clone","-q","--shared",repo/"editor/proofs/.lake/packages/batteries",battery],check=True)
    pin = json.loads((proofs/"lake-manifest.json").read_text())["packages"][0]["rev"]
    subprocess.run(["git","-C",battery,"checkout","-q","--detach",pin],check=True)
    subprocess.run(["lake","build","patchelf"],cwd=stage/"editor",check=True)
    native = stage/"editor/.lake/build/bin/patchelf"
    assert sha(native.read_bytes()) == "85e066bb3da41c1fad5296def9d57b674560951937639b3e1359ae43fc35516e"
    subprocess.run(["lake","build","NixPackage","Snapshot"],cwd=proofs,check=True)
    env = os.environ | {"LEAN_PATH":str(stage)+":"+subprocess.check_output(
        ["lake","env","printenv","LEAN_PATH"],cwd=proofs,text=True).strip()}
    for module in ("Dropped","Marker","Original","FittingFlag","Restricted","ReusedCacheViews","ReusedCacheConstruction",
                   "Connect","LengthPlacement","PngPackage","PngClient"):
        file = module+".lean"
        source = (active/"client" if module in ("LengthPlacement","PngPackage") else cached)/file
        (stage/file).write_bytes(subprocess.check_output(["git","-C",repo,"show",f"993ce00d2:{source.relative_to(repo)}"]))
        subprocess.run(["lean","-DwarningAsError=true","-o",module+".olean",file],cwd=stage, env=env,check=True)
    prep = package/"nix.py"
    sys.argv = [str(prep),str(native),str(native),str(builder),str(stage),str(repo)]
    exec(compile(prep.read_text().split("    requests=",1)[0]+"    verify(globals(),native,lean_env)\n",str(prep),"exec"),
         {"verify":verify,"native":native,"lean_env":env})
    subprocess.run(["leanchecker","--fresh","PngClient"],cwd=stage,env=env,check=True)
