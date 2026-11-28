"""Interpret the same pair of freshly edited clients under fixed competing provider contexts."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
joint = runpy.run_path(str(HERE.parent / "package/check.py"))
package = joint["package"]
moved, installed, compare = (package[k] for k in ("moved", "installed_zlib", "compare"))
n = compare.n
version = "ZLIB_1.2.9"
symbol = "uncompress2"
soname = installed.SONAME
base = "450f926d2"


interaction = runpy.run_path(str(HERE.parents[2] / "first-insertion-shared/interaction.py"))
h = interaction["helpers"]


def provider(file, env, libs, prefix=()):
    sample = moved.run(*prefix,file, env=env | {"LD_DEBUG": "bindings"},check=False)
    if sample.returncode == 127:
        m = re.search(r"error while loading shared libraries: ([^:]+):",sample.stderr.decode())
        assert m
        return {"missing":m[1]}
    assert sample.returncode == 0
    line, = [s for s in sample.stderr.decode().splitlines()
             if f"binding file {file} [" in s and re.search(r"symbol .uncompress2' \[ZLIB_1\.2\.9\]", s)]
    resolved = Path(re.search(r" to (.+?) \[", line)[1])
    role, = [k for k, v in libs.items() if resolved.samefile(v)]
    return {"provider":role, "process":sample.stdout.decode().strip()}


def check(work, native, fixtures=None):
    if fixtures is None:
        fixtures = work/"fixtures"
        fixtures.mkdir()
        h["prepare"](fixtures)
    root = work/"relocated"
    shutil.copytree(fixtures/"installed",root,ignore=shutil.ignore_patterns("bin"))
    (root/"bin").mkdir()
    original = fixtures/"zlib-first"
    subjects = {"original":original}
    sources = {}
    for legacy in (False,True):
        role = "rpath" if legacy else "runpath"
        for label,src,flag in [("first",original,False),("existing",fixtures/"zlib-existing",False),
                               ("nodeflib",fixtures/"zlib-existing",True)]:
            dest = root/"bin"/(label+"-"+role)
            argv = (["--force-rpath"] if legacy else [])+["--set-rpath",moved.REQUESTED]+(["--no-default-lib"] if flag else [])
            assert interaction["invoke"](native,src,dest,argv)
            subjects[dest.name] = dest
            sources[dest.name] = moved.sha(src)
    libs = {dir: root / dir / soname for dir in ("old", "lib")}
    libc = Path("/lib/aarch64-linux-gnu/libc.so.6")
    interp = Path(re.search(r"Requesting program interpreter: ([^\]]+)", compare.metadata.read(original, "-l"))[1])
    files = libs | {"system": libc, "interpreter": interp}
    objects = {key: compare.metadata.provider(file) for key, file in files.items()}
    for obj in objects.values():
        obj["definitions"] = [row for row in obj["definitions"] if row[:2] == [symbol, version]]
    needed = compare.metadata.headers(original)["NEEDED"]
    assert needed == [soname, libc.name, interp.name], needed
    diagnostics = moved.run(interp,"--list-diagnostics").stdout.decode()
    system_dirs = re.findall(r'^path.system_dirs\[.*?\]="([^"]+)"$',diagnostics,re.M)
    assert system_dirs
    defaults = [str(Path(d)) for d in system_dirs]
    cache = {}
    for k,file in re.findall(r"^\s*(\S+) \([^)]*\) => (.+)$",moved.run("/usr/sbin/ldconfig","-p").stdout.decode(),re.M):
        if k in needed:
            assert file.startswith(tuple(system_dirs))
            assert any(Path(file).samefile(Path(d)/k) for d in defaults if (Path(d)/k).is_file())
            cache.setdefault(k,[]).append(file)
    paths = [(moved.REQUESTED, root / "lib"), ("environment", root / "old"), *((d,Path(d)) for d in defaults)]
    items = []
    for text, directory in paths:
        for name in needed:
            possible = directory / name
            if possible.is_file():
                index, = [i for i,file in enumerate(files.values()) if possible.samefile(file)]
                items.append(f"(({n(text)},{n(name)}),{index})")
    def watched(file):
        slot, = re.findall(r"^(\w+)\s+\w+ R_AARCH64_JUMP_SLOT\s+\w+ uncompress2@ZLIB_1.2.9\s",
                           compare.metadata.read(file,"-r"),re.M)
        return int(slot,16)
    slots = [watched(original if not label.startswith(("existing","nodeflib")) else fixtures/"zlib-existing") for label in subjects]
    env, closure = compare.compile_reader(work, research_revision=base)
    assert (work / "ElfInput.lean").read_bytes() == subprocess.check_output(
        ["git", "show", f"{base}:research/denotation/package-binding/ElfInput.lean"], cwd=compare.native.REPO)
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "reader.patch"], cwd=work, check=True)
    shutil.copyfile(HERE / "Direct.lean", work / "Direct.lean")
    for module in ["ElfInput", "Direct"]:
        subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                       cwd=work, env=env, check=True, stdout=sys.stderr)
    witness_env = env
    if mathlib_root := os.environ.get("PATCHELF_MATHLIB"):
        mathlib = Path(mathlib_root).resolve()
        assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip() == (
            "25af27fb7047bced697eba2c9c7932584be12c21")
        libraries = [mathlib / ".lake/build/lib/lean", *sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))]
        math_env = env | {"LEAN_PATH": os.pathsep.join([*map(str, libraries), str(work)])}
        shutil.copyfile(HERE / "Factor.lean", work / "Factor.lean")
        subprocess.run(["lean", "-DwarningAsError=true", "-o", "Factor.olean", "Factor.lean"],
                       cwd=work, env=math_env, check=True)
        witness_env = math_env
    # Interpret before sampling the corresponding loader. The world supplies directory contents, aliases and scopes.
    declarations = ["import Direct", "open PackageBinding","open private search from PackageBinding",
              *compare.facts(objects),compare.WORLD, "def files := "+compare.lean_list(items)]
    script = declarations + [
              'local instance : Repr ByteArray where reprPrec b _ := "⟨" ++ repr b.data ++ "⟩"',
              "deriving instance Repr for PackageBinding.Import, PackageBinding.Package",
              "def predict (w : World String Nat) (env : List PackageBinding.Name) (q : Bool × Bool × Package) := Id.run do",
              f"  let defaults := {compare.lean_list(map(n,defaults))}",
              "  match directBinding w env defaults q with",
              "  | .ok [b] => return s!\"bound {b.named} {b.defining} {b.value}\"",
              "  | .error .missingDependency =>",
              "    let view := directView env q.2",
              "    let front := ElfDenotation.FiniteNeed.run (search (searchWorld w defaults q.1) view.runpath) ⟨view.needed,none⟩ w.resident",
              "    if let .missingAt i := front.stop then return \"missing \" ++ String.fromUTF8! view.needed[i]!",
              "    return \"inconsistent acquisition\"",
              "  | _ => return \"unexpected binding result\"",
              "def main (args : List String) : IO Unit := do",
              f"  let read := fun (item : String × Nat) => do IO.ofExcept (ElfInput.directSlots (← IO.FS.readBinFile item.1) [item.2])",
              f"  let qs ← (args.zip {slots}).mapM read",
              '  let [orig,firstR,oldR,flagR,firstL,oldL,flagL] := qs | throw (IO.userError "inputs")',
              '  unless !orig.1 && orig.2.2.runpath.isEmpty && !firstR.2.1 && firstL.2.1 && !oldR.1 && !oldL.1 &&',
              '    flagR.1 && flagL.1 && oldR.2 == flagR.2 && oldL.2 == flagL.2 &&',
              f'    firstR.2.2 == setRunpath [{n(moved.REQUESTED)}] orig.2.2 && firstL.2.2 == firstR.2.2 do throw (IO.userError "projection")']
    contexts = [("default",[],[]),("competing",["environment"],[]),("resident_zlib",["environment"],["old"]),
                ("explicit_libc",["system"],[]),("explicit_both",["environment","system"],[]),("resident_libc",[],["system"])]
    order = list(files)
    for label,dirs,preloads in contexts:
        prior = [f"⟨{order.index(k)},[{n(objects[k]['soname'])}]⟩" for k in ["interpreter",*preloads]]
        d = compare.lean_list(n(str(libc.parent) if a == "system" else a) for a in dirs)
        script += [f'  let w := world files {compare.lean_list(prior)} {compare.lean_list(map(compare.q,preloads))}',
                   f'  for q in qs do IO.println (predict w {d} q)']
    script += ['  IO.println "CAPTURE"','  IO.println (reprStr oldR.2.2)']
    (work/"Compare.lean").write_text("\n".join(script)+"\n")
    lean = subprocess.run(["lean","-DwarningAsError=true","--run","Compare.lean",*subjects.values()],
                          cwd=work,env=env,check=True,stdout=subprocess.PIPE,text=True).stdout
    observations,captured = lean.split("CAPTURE\n")
    results = {}
    iterator = iter(observations.splitlines())
    for label,dirs,preloads in contexts:
        runtime = moved.FIXED.copy()
        paths = {"environment":root/"old","system":libc.parent}
        if dirs:
            runtime["LD_LIBRARY_PATH"] = ":".join(str(paths[d]) for d in dirs)
        if preloads:
            runtime["LD_PRELOAD"] = ":".join(str(files[k]) for k in preloads)
        observed = {}
        for key,file in subjects.items():
            prediction = next(iterator)
            native_run = provider(file,runtime,libs)
            if "provider" in native_run:
                expected_version = {"old":"1.3","lib":"1.3.2"}[native_run["provider"]]
                assert native_run["process"] == f"42 {expected_version} relocated package"
            assert provider(file,runtime,libs,[interp,"--inhibit-cache"]) == native_run
            if "missing" in native_run:
                expect = "missing "+native_run["missing"]
            else:
                k = native_run["provider"]
                definition, = objects[k]["definitions"]
                expect = f"bound {k} {k} {definition[2]}"
            assert prediction == expect,(key,label,prediction,native_run)
            observed[key] = prediction
        results[label] = observed
    assert next(iterator,None) is None
    assert results["default"]["nodeflib-runpath"] == "missing libc.so.6" and results["default"]["original"] == "missing "+soname
    assert results["default"]["existing-runpath"] != results["default"]["nodeflib-runpath"]
    assert results["explicit_libc"]["nodeflib-runpath"] == results["resident_libc"]["nodeflib-runpath"] == results["default"]["existing-runpath"]
    assert results["competing"]["first-rpath"] != results["competing"]["first-runpath"]
    assert results["resident_zlib"]["first-rpath"] == results["resident_zlib"]["first-runpath"]
    # Serialize the observed package once. The kernel reduces the same finite world and interpreter.
    witness = declarations.copy()
    if mathlib_root:
        witness[0] = "import Factor"
    acquired = f"[⟨{order.index('interpreter')},[{n(objects['interpreter']['soname'])}]⟩]"
    witness += ["def captured : Package :=\n"+captured, "def installation := world files "+acquired+" []",
                "def defaults := "+compare.lean_list(map(n,defaults)),
                "theorem separated : directBinding installation [] defaults (true,false,captured) ≠",
                "    directBinding installation [] defaults (false,false,captured) := by",
                "  intro h", "  have bad := congrArg Except.isOk h", "  change false = true at bad", "  contradiction"]
    if mathlib_root:
        witness += ["theorem losesBinding : ¬ Function.FactorsThrough (directBinding installation [] defaults) Prod.snd :=",
                    "  binding_needs_defaults_policy (p := (false,captured)) separated"]
    witness += ["def main (args : List String) : IO Unit := do",
                '  let [old,flag] := args | throw (IO.userError "pairs")',
                f"  let read := fun (f : System.FilePath) => do IO.ofExcept (ElfInput.directSlots (← IO.FS.readBinFile f) [{watched(fixtures/'zlib-existing')}])",
                '  unless (← read old) == (false,false,captured) && (← read flag) == (true,false,captured) do throw (IO.userError "captured package")']
    (work/"Witness.lean").write_text("\n".join(witness)+"\n")
    subprocess.run(["lean","-DwarningAsError=true","-o","Witness.olean","Witness.lean"],cwd=work,env=witness_env,check=True,stdout=sys.stderr)
    subprocess.run(["lean","-DwarningAsError=true","--run","Witness.lean",subjects["existing-runpath"],subjects["nodeflib-runpath"]],cwd=work,env=witness_env,check=True,stdout=sys.stderr)
    subprocess.run(["leanchecker","--fresh","Witness"],cwd=work,env=witness_env,check=True)
    modules = [name for name in closure if not name.startswith("Batteries.")]+["Direct"]
    own = [work/(name.replace(".","/")+".lean") for name in modules]
    phase = runpy.run_path(str(HERE / "phase.py"))["phases"](work, fixtures, env, files, compare)
    return {"phase":phase,"native":moved.sha(native),"sources":sources,"slots":dict(zip(subjects,slots)),
            "project_lean_with_imports":sum(len(p.read_bytes().splitlines()) for p in own),
            "project_bytes_with_imports":sum(p.stat().st_size for p in own),"direct_lines":len((HERE/"Direct.lean").read_bytes().splitlines()),
            "providers":{k:moved.sha(v) for k,v in files.items()},"outputs":{k:moved.sha(v) for k,v in subjects.items()},
            "reader":moved.sha(work/"ElfInput.lean"),"default_dirs":defaults,"captured_witness":moved.sha(work/"Witness.lean"),"mathlib_factorization":bool(mathlib_root),"cache_hits":cache,"cases":results}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-role-meaning-") as tmp:
        work = Path(tmp)
        build = work/"build"
        build.mkdir()
        native = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else h["build"](build,True)
        print(json.dumps(check(work,native),indent=2))
