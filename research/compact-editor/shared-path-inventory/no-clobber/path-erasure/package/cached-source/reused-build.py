"""Replay the original-directory BUILD, both equivalent renderers and the final-window controls."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[6]
packet = here.relative_to(repo)
reference = "4e72cc28767c9d83f4705436ca4c81602fb8b866"
release = "392703b1941fe471ac03553830d08214620cf00a"
native_hash = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"


def source(rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", rev+":"+str(path)])


def packages(work, native):
    def run(*args):
        return subprocess.check_output(args, cwd=work)
    original = "/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16"
    builder = "/nix/store/jbcx062jzh1gv5rjmbri2rcpc9gjrx3n-patchelf-0.19.2/bin/patchelf"
    run(builder, "--build-resolution-cache", "--output", "cached.so", original)
    assert hashlib.sha256((work/"cached.so").read_bytes()).hexdigest() == "cc60f45325302c0ed0c44a917b5fedea896deafa23f7fc944b2f2238095236dd"
    paths = run(native, "--print-rpath", "cached.so").strip().split(b":")
    assert len(paths) == 2
    for i, directory in enumerate(paths):
        flags = ["--no-clobber-old-sections","--allowed-rpath-prefixes",directory,"--shrink-rpath"]
        run(native,*flags,"--output",f"source{i}.so","cached.so")
        run(native,*flags,"--build-resolution-cache","--output",f"final{i}.so","cached.so")
        names = run(native,"--print-needed",f"source{i}.so").splitlines()
        paths = [(n,directory+b"/"+n) for n in sorted(names) if os.access(directory+b"/"+n,os.R_OK)]
        (work/f"desc{i}").write_bytes(b"".join(n+b"\0="+p+b"\0" for n,p in paths)+b"\0")
    data = (work/"source1.so").read_bytes()
    h = struct.unpack_from("<HHIQQQIHHHHHH",data,16)
    ss = [struct.unpack_from("<IIQQQQIIQQ",data,h[5]+j*h[10]) for j in range(h[11])]
    sym, = (s for s in ss if s[1] == 2)
    pool = ss[sym[6]][4]
    slot, = (j for j in range(sym[4],sym[4]+sym[5],sym[9])
             if data[j+4] == 1 and data.startswith(b"completed.0\0",pool+struct.unpack_from("<I",data,j)[0]))
    for addr in (60,61):
        buf = bytearray(data)
        struct.pack_into("<QQ",buf,slot+8,addr,1)
        (work/f"watch{addr}.so").write_bytes(buf)


def equality_files(work):
    # Replay the exact historical functions under distinct declaration names.
    note = source(release,"editor/Editor/ResolutionNote.lean").decode()
    old = note[note.index("private def insert "):note.index("def stale ")]
    check = note[note.index("private def checked "):note.index("theorem publish_reads")]
    body = old.replace("private def insert ", "def previous ")
    body += check.replace("private def checked", "def priorChecked").replace("← insert src", "← previous src").replace(
        "def publish ", "def priorPublish ").replace(" <$> checked src", " <$> priorChecked src")
    base = "import Editor.ResolutionNote\nimport Batteries.Tactic.OpenPrivate\nopen Editor Editor.Header Editor.ResolutionNote\n"
    (work/"ReusedPriorInsert.lean").write_text(base+"open private storage zeros Editor.ResolutionNote.insert from Editor.ResolutionNote\nnamespace Prior\n"+body+
        "theorem identical b desc pg : previous b desc pg = Editor.ResolutionNote.insert b desc pg := rfl\n"+
        "theorem publishIdentical b desc pg : priorPublish b desc pg = publish b desc pg := rfl\nend Prior\n")
    views = source(release,"editor/Editor/ResolutionView.lean").decode()
    body = views[views.index("def mappedNotes "):views.index("end Editor.ResolutionNote")]
    body = body.replace("def mappedNotes ", "def oldMapped ").replace("def inspect ", "def oldInspect ").replace("← mappedNotes src", "← oldMapped src")
    (work/"ReusedPriorReaders.lean").write_text(base+"namespace Prior\n"+body+
        "theorem mapSame b ps p : oldMapped b ps p = mappedNotes b ps p := rfl\n"+
        "theorem fileSame b : oldInspect b = inspect b := rfl\nend Prior\n")
    code = source(reference,packet/"ReusedCacheViews.lean").decode().replace("namespace ReusedCache","namespace PriorProjection").replace("end ReusedCache","end PriorProjection")
    (work/"ReusedPriorViews.lean").write_text(code)
    code = source(reference,packet/"ReusedCacheConstruction.lean").decode().replace("import ReusedCacheViews",
        "import ReusedCacheConstruction\nimport ReusedPriorViews\nimport ReusedPriorInsert").replace("namespace ReusedCache","open PriorProjection\nnamespace PriorConstruction").replace("end ReusedCache","end PriorConstruction")
    start,end = code.index("structure Output "),code.index("theorem insertion ")
    code = code[:start]+"abbrev Output := ReusedCache.Output\n"+code[end:]
    start,end = code.index("structure Post "),code.index("def post ")
    code = code[:start]+"abbrev Post := ReusedCache.Post\n"+code[end:]
    code = code.replace("Editor.ResolutionNote.insert src desc none =", "Prior.previous src desc none =").replace(
        "unfold Editor.ResolutionNote.insert", "unfold Prior.previous").replace(
        "  · unfold publish checked", "  · simp only [Prior.identical] at built\n    unfold publish checked").replace("#print axioms ReusedCache.buildWith","")
    (work/"ReusedPriorConstruction.lean").write_text(code)
    shutil.copyfile(here/"ReusedCacheAgreement.lean",work/"ReusedCacheAgreement.lean")


def replay(work, editor, variant, kernel):
    work.mkdir()
    release_lean = editor/".lake/build/lib/lean/Editor"
    for name in ("ResolutionNote","ResolutionView"):
        path = Path("editor/Editor")/(name+".lean")
        (work/path).parent.mkdir(parents=True,exist_ok=True)
        (work/path).write_bytes(source(release,path))
    (work/packet).mkdir(parents=True)
    for name in ("ReusedCacheConstruction","ReusedCacheViews"):
        path = packet/(name+".lean")
        (work/path).write_bytes(source(reference,path))
    for patch in (["build-renderer.patch","build-views.patch"] if variant=="shared" else
                  ["build-renderer.patch"] if variant=="renderer" else []):
        subprocess.run(["git","apply",here/patch],cwd=work,check=True)
    # Bring the frozen interfaces into the same module root as the two local replacements.
    (work/"Editor").mkdir()
    compiled = {"ResolutionNote","ResolutionView"} if variant != "reference" else set()
    for file in release_lean.iterdir():
        if file.name.split(".",1)[0] not in compiled:
            (work/"Editor"/file.name).symlink_to(file)
    for name in compiled:
        shutil.copyfile(work/"editor/Editor"/(name+".lean"),work/"Editor"/(name+".lean"))
    for name in ("ReusedCacheViews","ReusedCacheConstruction"):
        shutil.copyfile(work/packet/(name+".lean"),work/(name+".lean"))
    path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=editor/"proofs",text=True).strip()
    env = os.environ | {"LEAN_PATH":str(work)+os.pathsep+path}
    def compile(name):
        subprocess.run(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",name+".olean",name+".lean"],cwd=work,env=env,check=True)
    if compiled:
        for name in ("Editor/ResolutionView","Editor/ResolutionNote"):
            compile(name)
    for name in ("ReusedCacheViews","ReusedCacheConstruction"):
        compile(name)
    checked = "ReusedCacheConstruction"
    if compiled:
        equality_files(work)
        for name in ("ReusedPriorReaders","ReusedPriorInsert","ReusedPriorViews","ReusedPriorConstruction","ReusedCacheAgreement"):
            compile(name)
        checked = "ReusedCacheAgreement"
    if kernel:
        subprocess.run(["leanchecker","--fresh",checked],cwd=work,env=env,check=True)
    for name in ["source0.so","source1.so","final0.so","final1.so","desc0","desc1","watch60.so","watch61.so"]:
        (work/name).symlink_to(work.parent/name)
    subprocess.run(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000",here/"ReusedCacheCases.lean"],cwd=work,env=env,check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor",type=Path,help="built editor directory at the selected release")
    parser.add_argument("--fresh",action="store_true",help="fresh kernel recheck of each source constructor")
    args = parser.parse_args()
    editor = args.editor.resolve()
    native = editor/".lake/build/bin/patchelf"
    assert hashlib.sha256(native.read_bytes()).hexdigest() == native_hash
    for src in subprocess.check_output(["git","-C",repo,"ls-tree","-r","--name-only",release,"editor"],text=True).splitlines():
        if src.endswith((".lean",".cpp","/lean-toolchain","/lake-manifest.json",".toml")):
            assert (editor/Path(src).relative_to("editor")).read_bytes() == source(release,src),src
    with tempfile.TemporaryDirectory(prefix="patchelf-reused-build-") as tmp:
        work = Path(tmp)
        packages(work,native)
        for variant in ("reference","renderer","shared"):
            replay(work/variant,editor,variant,args.fresh)
