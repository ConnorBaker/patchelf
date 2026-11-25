"""Build the shared reader on frozen editors, check the original laws, replay ordinary edits."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MEANING = HERE.parent
DIRECT = MEANING.parent / "retirement/selected"
direct = runpy.run_path(str(DIRECT/"replay.py"))
joint = runpy.run_path(str(MEANING/"joint-file.py"))
ROOT, ENV = direct["ROOT"], direct["ENV"]
cost = joint["cost"]


def run(args, at, env=ENV):
    subprocess.run(args, cwd=at, env=env, check=True, stdout=sys.stderr)


def apply(patch, at):
    run(["patch", "-s", "-p1", "-i", patch], at)


def compare_reader(editor, work):
    # Extract the former declarations from the source revision independently of the new reader.
    def old(name, first, last):
        def declaration(revision):
            t = subprocess.check_output(["git", "show", f"{revision}:editor/Editor/{name}.lean"], cwd=ROOT).decode()
            return t[t.index(first):t.index(last,t.index(first))]
        source = declaration(direct["SOURCE"])
        assert source == declaration(joint["h"]["s"]["release"])
        return source
    view = (MEANING/"JointWords.lean").read_text()
    (work/"Equality.lean").write_text("""import Named
open Editor Header Dynamic
open private programFor require backing effectiveRead sourcePages from Editor.Dynamic
namespace PreviousSection
open Section
""" + old("Section","def site (","private theorem header_frame") + """end PreviousSection
namespace PreviousPrefix
private abbrev E := Except String
""" + old("Dynamic","def prefixSite (","def debugWords").replace("Section.site","PreviousSection.site") +
        view[view.index("def wordsAt "):view.index("/-- ELF64")] + """
theorem site_eq (b name : ByteArray) : PreviousSection.site b name = Section.site b name := rfl
theorem prefixSite_eq (b : ByteArray) (worlds : Option (List Nat)) (named : Bool) :
    prefixSite b worlds named = Dynamic.prefixSite b worlds named := rfl
theorem bytes_eq (b : ByteArray) : prefixWords b = Dynamic.prefixWords b := by
  rw [Dynamic.prefixWords_source]; rfl
theorem view_eq (v : View) : wordsAt v = Dynamic.prefixWordsAt v := by
  simp [wordsAt,Dynamic.prefixWordsAt,Dynamic.prefixSite,Section.site,bind_assoc]
theorem scheduled_eq (b : ByteArray) (ws : Writes) :
    Dynamic.prefixWordsAt (View.schedule b ws) = prefixWords (emit b ws) := by
  rw [View.schedule_eq,bytes_eq]; rfl
end PreviousPrefix
""")


def comparison_inputs(work, name):
    if name == "paired":
        editor = work / "editor"
        joint["h"]["build"](work, True)
        for f in ("array-rows.patch","joint-file.patch"):
            apply(MEANING/f, editor)
    else:
        editor = direct["extract"](work)
        if name == "direct":
            (work/"Original.lean").write_text(direct["snapshot"]((editor/"Editor/Dynamic.lean").read_text()))
            apply(DIRECT/"direct.patch", editor)
    return editor


def proof_environment(work, editor):
    return ENV | {"LEAN_PATH":os.pathsep.join(map(str,[work,editor/".lake/build/lib/lean",
        editor/"proofs/.lake/build/lib/lean", editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}


def paired_native(work, editor, exe, env):
    # Bind the reader prediction to three actual paired commands, including a guest using compiled _DYNAMIC.
    h, moved = joint["h"], joint["moved"]
    old = json.loads((MEANING/"joint-file.json").read_text())["cases"]
    fixtures = work/"fixtures"
    fixtures.mkdir()
    h["prepare"](fixtures)
    h["mutate"](fixtures)
    shutil.copytree(fixtures/"installed", work/"relocated")
    (work/"relocated/bin").mkdir()
    (work/"prefix").symlink_to(work/"relocated")
    for file in ("compress-client.c","vexe.map"):
        shutil.copyfile(fixtures/file, work/file)
    debug = runpy.run_path(str(MEANING/"linked-pages.py"))["compiled_debug_source"](work)[0]
    (work/"Probe.lean").write_text(joint["CHECK"])
    mid, out = work/"predicted-mid", work/"predicted-out"
    for src in (fixtures/"vexe",fixtures/"zlib-first",debug):
        path = h["s"]["path"] if src.name == "vexe" else moved.REQUESTED
        proc = subprocess.check_output(["lean","Probe.lean"],cwd=work,env=env | {"SOURCE":str(src),
            "MIDFILE":str(mid),"FINALFILE":str(out),"SPELLING":path})
        before = old[src.name]
        assert (moved.sha(src),moved.sha(mid),moved.sha(out),list(map(int,proc.split()))) == (
            before["source"],before["intermediate"],before["output"],before["predicted"])
        named, flag = ["--set-rpath",path], ["--no-default-lib"]
        dest = work/"relocated/bin/trial"
        for args in (named,named+flag,flag+named,["--print-rpath"]+named+flag):
            shutil.copy2(src,dest)
            res = moved.run(exe,*args,dest,env=moved.FIXED)
            assert res.stdout == (b"\n" if "--print-rpath" in args else b"")
            assert dest.read_bytes() == (mid if args==named else out).read_bytes()
        if src == debug:
            assert moved.run(dest,env=moved.FIXED | {"LD_LIBRARY_PATH":h["libdir"]}).stdout == b"42 1.3.2 relocated package\n"
    return {k:v["output"] for k,v in old.items()}


def measure(work, name):
    editor = comparison_inputs(work, name)
    if name == "control":
        apply(HERE/"control.patch",editor)
    else:
        apply(HERE/"view.patch",editor)
    run(["lake","build","patchelf"],editor)
    run([sys.executable,"-B",MEANING/"audit.py",editor],ROOT)
    exe = editor/".lake/build/bin/patchelf"
    m = cost(exe)
    result = {k:m[k] for k in ("sha256","lines","source_bytes")}
    env = proof_environment(work,editor)
    modules = []
    extra = []
    if name != "control":
        compare_reader(editor, work)
        modules += ["Equality"]
    if name == "direct":
        for n in ("Inclusion","Source"):
            shutil.copyfile(DIRECT/(n+".lean"),work/(n+".lean"))
        inclusion = work/"Inclusion.lean"
        inclusion.write_text(inclusion.read_text().replace("import Snapshot", "import Original"))
        apply(HERE/"Source.patch",work)
        modules += ["Original","Inclusion","Source"]
        extra += ["Inclusion","Source"]
    if name == "paired":
        shutil.copyfile(MEANING/"JointFile.lean", work/"JointFile.lean")
        apply(HERE/"JointFile.patch",work)
        modules += ["JointFile"]
        extra += ["JointFile"]
    if modules:
        for mod in modules:
            run(["lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean"],work,env)
        (work/"All.lean").write_text("import Audit\n"+"".join("import "+n+"\n" for n in modules))
        run(["lean","-o","All.olean","All.lean"],work,env)
        run(["leanchecker","--fresh","All"],work,env)
    result["verified"] = ["Audit",*modules]
    result["public_proofs"] = {n: {"lines":len((work/(n+".lean")).read_bytes().splitlines()),
        "source_bytes":(work/(n+".lean")).stat().st_size} for n in extra}
    if name == "direct":
        p = direct["package"]
        observed = direct["evidence"](work,exe,p["reference"](work),env)
        old = json.loads((DIRECT/"result.json").read_text())
        for field in ("source_reads","capacity","package"):
            assert observed[field] == old[field], field
        result["package_comparisons"] = sorted(observed["source_reads"])
    if name == "paired":
        result["public_outputs"] = paired_native(work,editor,exe,env)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("variant", choices=["selected","direct","paired","control"])
    name = parser.parse_args().variant
    with TemporaryDirectory(prefix="patchelf-reader-"+name+"-") as tmp:
        print(json.dumps(measure(Path(tmp),name),indent=2))
