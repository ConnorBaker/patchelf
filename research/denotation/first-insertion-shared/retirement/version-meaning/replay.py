"""Compare selected Lean file readers with GNU versioned lookup on the upstream LLD example."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
RELEASE = "10bfd8e4e809cff2f68263ddd231ad6f2e920dca"
prior = ROOT / "research/compact-editor/active-table-source"
h = runpy.run_path(str(prior / "lld-first/readers/replay.py"))
run = h["run"]
sys.path.insert(0, str(ROOT / "research/denotation/package-binding"))
import compare


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def compile_twins(w):
    sub = Path("scratch/verdef-relocate")
    names = ("MYAPP_1.0", "MYAPP_2.0")
    for tag, role in zip(names, ("version-one", "version-two")):
        script = "\n".join(name+" { "+("global: exported_api; " if name == tag else "")+
                           ("local: *; " if name == names[0] else "")+"};" for name in names)
        (w / sub / "vexe.map").write_text(script+"\n")
        run("cc", "-O0", "-no-pie", "-fno-pie", "-fuse-ld=lld", "-rdynamic",
            "-Wl,--version-script="+str(sub/"vexe.map"), "-o", sub/"vexe-lld", sub/"vexe.c", cwd=w)
        shutil.copy2(w / sub / "vexe-lld", w / role)
    a = (w / "version-one").read_bytes()
    b = (w / "version-two").read_bytes()
    sections = dict(h["directory"](a)[3])
    versym, = [s for s in sections.values() if s[1] == 0x6fffffff]
    delta = [i for i in range(versym[4], versym[4]+versym[5]) if a[i] != b[i]]
    ordinal_byte, = delta
    assert a[ordinal_byte] == 2 and b[ordinal_byte] == 3
    return {"versym_byte":ordinal_byte, "versions":[2,3]}


def check(w):
    h["sources"](w)
    src = w / "vexe-lld"
    assert sha(src) == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    for name in ["elf.h", "patchelf.h", "patchelf.cc"]:
        (w / name).write_bytes(run("git","-C",ROOT,"show", h["SHA"]+":src/"+name).stdout)
    run("c++","-std=c++17","-O1","patchelf.cc","-o","upstream",cwd=w)
    moved = w / "upstream-edited"
    run(w/"upstream", "--set-rpath", h["REQUEST"], "--output", moved, src)
    moved.chmod(0o755)
    assert b"(RUNPATH)" not in run("readelf","-dW",src).stdout
    path_rows = [row for row in run("readelf","-dW",moved).stdout.splitlines() if b"(RUNPATH)" in row]
    assert len(path_rows) == 1 and ("["+h["REQUEST"]+"]").encode() in path_rows[0]
    changed = compile_twins(w)
    old, new = "MYAPP_1.0", "MYAPP_2.0"
    probe = (prior / "version-package/version-reader.c").read_text()
    for want, absent in ((old,new),(new,old)):
        (w / "probe.c").write_text(probe.replace(old,"ACTUAL").replace(new,absent).replace("ACTUAL",want))
        run("cc","-Wall","-Wextra","-Werror","-shared","-fPIC","probe.c","-ldl","-o",want+".so",cwd=w)
    cases = {}
    for name, version in [("vexe-lld",old), ("upstream-edited",old), ("version-one",old),
                          ("version-two",new)]:
        file = w / name
        answers = {}
        for want in (old, new):
            proc = run(file,env=h["FIXED"] | {"LD_PRELOAD":str(w/(want+".so"))},check=False)
            assert (proc.returncode, proc.stdout, proc.stderr) == (
                (0,b"42",f"exported_api@{want}=42\n".encode()) if want == version else (2,b"",b""))
            answers[want] = proc.returncode
        cases[name] = {"sha256":sha(file),"verdef_va":h["versions"](file),"lookup_exits":answers}
    assert cases["vexe-lld"]["verdef_va"] != cases["upstream-edited"]["verdef_va"]
    assert len({cases[f]["verdef_va"] for f in ("version-one","version-two")}) == 1
    compare.RELEASE = RELEASE
    env, closure = compare.compile_reader(w)
    module = ROOT/"research/denotation/first-runpath/contract/Definition.lean"
    shutil.copyfile(module, w/"Definition.lean")
    subprocess.run(["lean","-DwarningAsError=true","-o","Definition.olean","Definition.lean"],check=True,cwd=w,env=env)
    subprocess.run(["leanchecker","--fresh","Definition"],check=True,cwd=w,env=env,stdout=sys.stderr)
    shutil.copyfile(HERE/"Compare.lean",w/"Compare.lean")
    observed = subprocess.check_output(["lean","-DwarningAsError=true","Compare.lean"],cwd=w,env=env,text=True)
    # Dynamic.lean is already linked by the selected executable. Charge the research
    # adapter and the parts of its transitive import graph outside that executable separately.
    rsp = (ROOT/"editor/.lake/build/bin/patchelf.rsp").read_text().splitlines()
    product = {x.split("/ir/")[1].removesuffix('.c.o.export"')+".lean" for x in rsp if x.endswith('.c.o.export"')}
    project = [w / (n.replace(".","/")+".lean") for n in closure if not n.startswith("Batteries.")]
    def lines(p): return len(p.read_bytes().splitlines())
    reader_lines = sum(map(lines,project)) + lines(module)
    proof_driver_lines = lines(HERE/"Compare.lean")
    extra = [p for p in project if str(p.relative_to(w)) not in product]
    return {"project_reader_lines_including_adapter":reader_lines,
            "project_reader_lines_beyond_linked_editor":sum(map(lines,extra))+lines(module),
            "outside_linked_editor":[str(p.relative_to(w)) for p in extra]+["Definition.lean"],
            "project_reader_bytes_including_adapter":sum(p.stat().st_size for p in project)+module.stat().st_size,
            "project_reader_modules":len(project)+1,
            "transitive_project_inputs":{str(p.relative_to(w)):lines(p) for p in project},
            "comparison_lean_lines":proof_driver_lines, "release":RELEASE, "upstream":h["SHA"], "upstream_native":sha(w/"upstream"), "lookup_reader":sha(module),
            "closure":hashlib.sha256(json.dumps(closure,sort_keys=True).encode()).hexdigest(),
            "physical_fields":changed, "cases":cases, "lean":observed.splitlines()}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="version-meaning-") as scratch:
        print(json.dumps(check(Path(scratch)),indent=2))
