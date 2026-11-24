"""Cold-check the source law on selected 392703b19 and run actual package readers/CLI."""
from pathlib import Path
import hashlib
import io
import json
import os
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[6]
revision = "392703b1941fe471ac03553830d08214620cf00a"
editor = repo/"editor/.lake/build/bin/patchelf"
builder = Path("/nix/store/jbcx062jzh1gv5rjmbri2rcpc9gjrx3n-patchelf-0.19.2/bin/patchelf")
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

def controls(src, work, directory):
    h, programs, sections = directory(src)
    i, at, cache = sections[b".note.nixos.ldcache"]
    j, tail, _ = sections[b".shstrtab"]
    assert i < j == h[11]-1 and j == h[12]
    def exchanged(a, b, width):
        x = bytearray(src)
        x[a:a+width], x[b:b+width] = x[b:b+width], x[a:a+width]
        return x
    note, = (a for a, p in programs if p[0] == 4)
    stack, = (a for a, p in programs if p[0] == 0x6474e551)
    (work/"reordered.so").write_bytes(exchanged(note, stack, h[8]))
    last = exchanged(at, tail, h[10])
    struct.pack_into("<H", last, 62, i)
    (work/"last.so").write_bytes(last)
    syms = sections[b".symtab"][2]
    comment = sections[b".comment"][0]
    sym, = (pos for pos in range(syms[4],syms[4]+syms[5],syms[9])
            if src[pos+4] == 3 and struct.unpack_from("<H",src,pos+6)[0] == comment)
    referenced = bytearray(src)
    struct.pack_into("<HQ",referenced,sym+6,i,cache[3])
    (work/"referenced.so").write_bytes(referenced)

def verify(g):
    w, cached, prefix = g["w"], g["cached"], g["glibc"]
    assert digest(cached) == "cc60f45325302c0ed0c44a917b5fedea896deafa23f7fc944b2f2238095236dd"
    assert len(g["data"]["needed"]) == 4
    controls(cached.read_bytes(), w, g["directory"])
    subprocess.run(["lean","DropCases.lean"],cwd=w,check=True,
                   env=lean_env|{"SHRINK_TARGET":prefix})
    listing = subprocess.check_output(["readelf","-sW",w/"referenced.so"]).splitlines()
    assert any(row.split()[3:] == [b"SECTION",b"LOCAL",b"DEFAULT",b"27",b".note.nixos.ldcache"] for row in listing)
    a,b = cached.read_bytes(), (w/"cached.dropped").read_bytes()
    assert len(a) == len(b) and sum(x != y for x,y in zip(a,b)) == 375
    shstr = g["directory"](a)[2][b".shstrtab"][2]
    pos, size = shstr[4:6]
    assert size == 273 and a[pos:pos+size] == b[pos:pos+size]
    for label in ("cached","reordered","last","referenced"):
        src = w/(label+".so")
        assert g["observe"](src,g["first"])["cache"]
        if label in ("cached","reordered"):
            assert g["observe"](w/(label+".dropped"),g["first"])["cache"] == []
        for keep in (False,True):
            args = (["--no-clobber-old-sections"] if keep else [])+["--allowed-rpath-prefixes",prefix,"--shrink-rpath"]
            dst = w/"published.so"
            dst.write_bytes(b"sentinel")
            result = g["run"](editor,*args,"--output",dst,src,check=False)
            if label == "referenced":
                assert result.returncode and b"cache section has another owner" in result.stderr
                assert dst.read_bytes() == b"sentinel"
                print(label,keep,"refused, sentinel retained")
                continue
            assert result.returncode == 0 and not result.stdout and not result.stderr
            assert g["run"](editor,"--print-rpath",dst).stdout == (prefix+"\n").encode()
            assert g["run"](editor,"--print-needed",dst).stdout == g["needed"]
            read = g["observe"](dst,g["system"])
            assert read["cache"] == []
            if label != "last":
                assert dst.read_bytes() == (w/(label+".expected")).read_bytes()
            print(label,keep,digest(dst),read["pixel"],read["inflate"])
            if label == "cached":
                combined = w/"rebuilt.so"
                g["run"](editor,*args,"--build-resolution-cache","--output",combined,src)
                entries, = g["observe"](combined,g["system"])["cache"]
                assert len(entries) == 8 and "libz.so.1" not in entries[::2]
                assert combined.read_bytes()[pos:pos+size] == a[pos:pos+size]
                assert digest(combined) == "84cad16e5c53527d35047bf4c021ca871d0e9838b1d4bf9d0f5c67da5959f1b4"

geometry = sys.argv[1:] in (["--geometry"], ["--shared-geometry"])
reference = sys.argv[1:] == ["--geometry-reference"]
shared = sys.argv[1:] in (["--shared"], ["--shared-geometry"])
compound = shared or geometry or reference or sys.argv[1:] == ["--compound"]
client = repo/"research/compact-editor/active-table-source/client"
if sys.argv[1:] and not compound:
    raise SystemExit("usage: drop-original.py [--compound | --shared | --geometry-reference | --geometry | --shared-geometry]")
if not (shared or geometry):
    assert digest(editor) == "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
with tempfile.TemporaryDirectory(prefix="patchelf-drop-source-") as tmp:
    stage = Path(tmp)
    archived = subprocess.check_output(["git","-C",repo,"archive",revision,"editor"])
    with tarfile.open(fileobj=io.BytesIO(archived),mode="r:") as archive:
        archive.extractall(stage,filter="data")
    optional = here
    if shared:
        optional = stage/here.relative_to(repo)
        optional.mkdir(parents=True)
        for name in ("Dropped.lean", "ReusedCacheViews.lean", "ReusedCacheConstruction.lean"):
            shutil.copyfile(here/name, optional/name)
        for patch in ("build-renderer.patch", "build-views.patch", "build-dropped.patch"):
            subprocess.run(["git", "apply", here/patch], cwd=stage, check=True)
    if geometry:
        subprocess.run(["git", "apply", client.parent/"payload/layout.patch"], cwd=stage, check=True)
    proofs = stage/"editor/proofs"
    battery = proofs/".lake/packages/batteries"
    battery.parent.mkdir(parents=True)
    subprocess.run(["git","clone","-q","--shared",repo/"editor/proofs/.lake/packages/batteries",battery],check=True)
    pin = json.loads((proofs/"lake-manifest.json").read_text())["packages"][0]["rev"]
    subprocess.run(["git","-C",battery,"checkout","-q","--detach",pin],check=True)
    if shared or geometry:
        goals = ["Audit"]
        subprocess.run(["lake", "build", "patchelf"], cwd=stage/"editor", check=True)
        editor = stage/"editor/.lake/build/bin/patchelf"
        expected = {
            (True, False): "93edd8936caa70ea1ef4a1405d4c35dee068c53f915b8f284b954826bc5fe2fb",
            (False, True): "4fdbf8dc8ae5dc95d4e4b03150023893b3e7e2d0551eed7e1c1ccad0036d6258",
            (True, True): "6eaf4cffe29cbb4af34c9c6040d8ce7b94806d66ed8c8d50221ccae72ca5289a",
        }
        assert digest(editor) == expected[shared, geometry]
    else:
        goals = ["NixPackage","Snapshot"] if compound else ["PathConstruction"]
    subprocess.run(["lake","build",*goals],cwd=proofs,check=True)
    lean_path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=proofs,text=True).strip()
    lean_env = os.environ|{"LEAN_PATH":str(stage)+":"+lean_path}
    modules = ["Dropped","Marker","Original"]
    if compound:
        modules.extend(["FittingFlag","Restricted","ReusedCacheViews","ReusedCacheConstruction","Connect","PngPlacement","PngPackage","PngClient"])
    if geometry:
        modules[modules.index("PngPlacement")] = "LengthPlacement"
        modules.append("Inclusion")
    for module in modules:
        name = module+".lean"
        source = (repo/"research/compact-editor/resolution-note/first-build/affine-resource/ordered-programs"/name
                  if module == "PngPlacement" else here/name)
        if shared and (optional/name).exists():
            source = optional/name
        if geometry and (client/name).exists():
            source = client/name
        shutil.copyfile(source,stage/name)
        subprocess.run(["lean","-DwarningAsError=true","-o",module+".olean",name],cwd=stage,env=lean_env,check=True)
    if geometry:
        runpy.run_path(str(client/"inclusion.py"))["compile_laws"](repo, stage, lean_env)
    root_module = "PngClient" if compound else "Original"
    if shared or geometry:
        root_module = "SharedPublication"
        (stage/"SharedPublication.lean").write_text("import Audit\nimport PngClient\n" + ("import PackageInclusion\n" if geometry else ""))
        subprocess.run(["lean", "-o", "SharedPublication.olean", "SharedPublication.lean"],
                       cwd=stage, env=lean_env, check=True)
    subprocess.run(["leanchecker","--fresh",root_module],cwd=stage,env=lean_env,check=True)
    def prepared(g):
        if geometry or reference:
            runpy.run_path(str(client/"alignment.py"))["verify"](g,here,lean_env,geometry)
            return
        if compound:
            runpy.run_path(str(here/"compound-original.py"))["verify"](g,here/"CompoundCases.lean",lean_env)
            return
        shutil.copyfile(here/"DropCases.lean",g["w"]/"DropCases.lean")
        verify(g)
    prep = here.parent/"nix.py"
    sys.argv = [str(prep),str(editor),str(editor),str(builder),str(stage),str(repo)]
    exec(compile(prep.read_text().split("    requests=",1)[0]+"    prepared(globals())\n",str(prep),"exec"),
         {"prepared":prepared})
