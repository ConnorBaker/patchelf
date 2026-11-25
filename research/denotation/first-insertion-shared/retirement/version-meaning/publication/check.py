"""Compile the historical ordinary file law; exercise its reports, failures and source qualifier."""
import argparse
import hashlib
import json
import os
import runpy
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FROZEN = json.loads((HERE.parent / "same-file.json").read_text())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fixtures(work):
    """Link the two original LLD names, version twins and independent GNU BFD control."""
    work.mkdir()
    compiler = runpy.run_path(str(HERE.parent/"replay.py"))
    compiler["h"]["sources"](work)
    compiler["compile_twins"](work)
    subprocess.run(["cc","-O0","-no-pie","-fno-pie","-fuse-ld=bfd","-rdynamic",
                    "-Wl,--version-script=vexe.map","-o","vexe-bfd","vexe.c"],cwd=work,check=True)
    return work


def proof_inputs(search_paths):
    """Record research modules resolved before the product's ordinary Lake facets."""
    inputs = {}
    pending = ["CallbackSource"]
    while pending:
        name = pending.pop()
        if name in inputs:
            continue
        facet = next((d/(name+".olean") for d in search_paths if (d/(name+".olean")).is_file()), None)
        if facet is None:
            continue
        source = facet.with_suffix(".lean")
        data = source.read_bytes()
        inputs[name] = dict(source=sha(source), facet=sha(facet), lines=len(data.splitlines()), bytes=len(data))
        pending.extend(line.split()[-1] for line in data.decode().splitlines() if line.startswith("import "))
    assert "CallbackSource" in inputs and "CallbackPlan" in inputs
    return inputs


def controls(build, work, virgin, expected_native):
    native = build / "editor/.lake/build/bin/patchelf"
    assert sha(native) == expected_native
    original = virgin / "vexe-lld"
    original_hash = sha(original)
    assert original_hash == FROZEN["cases"]["vexe-lld"]["sha256"]
    emitted = FROZEN["cases"]["callback"]["sha256"]
    expected = {"success": (0, emitted), "read-error": (1, None), "write-error": (1, original_hash),
                "stdout-error": (1, original_hash), "buffered-full": (0, emitted), "oversize": (1, original_hash)}
    rows = []
    target = work / "package"
    env = {k: os.environ[k] for k in ["PATH","HOME"] if k in os.environ} | {"LANG":"C","LC_ALL":"C"}
    for position in ("off", "before", "after"):
        report = position != "off"
        for case in expected:
            if not report and case in ["stdout-error", "buffered-full"]:
                continue
            if target.exists():
                target.chmod(0o700)
                target.unlink()
            if case != "read-error":
                shutil.copy2(original, target)
                target.chmod(0o400 if case == "write-error" else 0o700)
            argv = (["stdbuf","-o0"] if case == "stdout-error" else [])+[native]
            if position == "before":
                argv.append("--print-rpath")
            argv.extend(["--set-rpath", "/lib/"+"r"*3000 if case == "oversize" else FROZEN["request"]])
            if position == "after":
                argv.append("--print-rpath")
            argv.append("package")
            with open("/dev/full","wb",buffering=0) as sink:
                full = case in ("stdout-error","buffered-full")
                run = subprocess.run(argv, cwd=work, env=env, stdout=sink if full else subprocess.PIPE, stderr=subprocess.PIPE)
            got = sha(target) if target.exists() else None
            assert (run.returncode,got) == expected[case], (case,run,got)
            if not full:
                assert run.stdout == (b"\n" if report and case != "read-error" else b"")
            if case == "oversize":
                assert run.stderr == b"patchelf: no suitable startup DYNAMIC mapping\n"
            if run.returncode:
                assert run.stderr.startswith(b"patchelf: ")
            rows.append(dict(case=case,print=position,exit=run.returncode,file=got,
                             stdout=None if full else run.stdout.decode(),stderr=run.stderr.decode()))
    return dict(native=sha(native),original=original_hash,request=FROZEN["request"],cases=rows)


def file_proof(build, work, dependencies, virgin, expected_native):
    editor = build / "editor"
    directory = work / "cases"
    directory.mkdir()
    source = virgin / "vexe-lld"
    native = editor / ".lake/build/bin/patchelf"
    assert sha(native) == expected_native
    native_env = {k: os.environ[k] for k in ["PATH","HOME"] if k in os.environ} | {"LANG":"C","LC_ALL":"C"}
    edited = work / "edited"
    shutil.copy2(source, edited)
    request = FROZEN["request"]
    subprocess.run([native, "--set-rpath", request, edited], env=native_env, check=True)
    assert sha(edited) == FROZEN["cases"]["callback"]["sha256"]
    originals = dict(official=(source,request),missing_symbol=(source,request), alternate=(source,"$ORIGIN/private"), empty=(source,""),
                     repeated=(edited,request), other_output_path=(virgin / "vexe",request), long=(source,"/lib/"+"r"*3000))
    for size in (2098,2099):
        originals["edge-"+str(size)]=(source,"/"+"r"*(size-1))
        prefix="$ORIGIN/"
        pairs,rest=divmod(size-len(prefix),2)
        originals["utf8-"+str(size)]=(source,prefix+"é"*pairs+"r"*rest)
    for version in ("version-one", "version-two", "vexe-bfd"):
        originals[version]=(virgin/version,request)
    for name,(file,path) in originals.items():
        case = directory / name
        case.mkdir()
        shutil.copy2(file, case/"input")
        (case/"request").write_text(path)
        (case/"symbol").write_text("does_not_exist" if name == "missing_symbol" else "exported_api")
    sdk = Path(os.environ.get("LEAN_SDK_BIN", Path.home()/".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))
    env = os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"],
        "LEAN_PATH":os.pathsep.join(map(str,[work,*dependencies,build,editor/".lake/build/lib/lean",
            editor/"proofs/.lake/build/lib/lean",editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"])),
        "CALLBACK_PUBLIC_CASES":str(directory)}
    module = work / "CallbackPublic.lean"
    shutil.copyfile(HERE/module.name, module)
    def run(*cmd, **kwargs):
        return subprocess.run(cmd, cwd=work, env=env, check=True, **kwargs)
    shutil.copyfile(HERE/"prior/Prior.lean",work/"Prior.lean")
    run("lean","-DwarningAsError=true","-o","Prior.olean","Prior.lean")
    run("lean","-DwarningAsError=true","-o","CallbackPublic.olean",module.name)
    run("leanchecker","--fresh","CallbackPublic")
    (work/"Audit.lean").write_text("import CallbackPublic\n#print axioms CallbackPublic.qualify\n#print axioms CallbackPublic.readFailure\n#print axioms CallbackPublic.refusal\n")
    axioms = run("lean","Audit.lean",capture_output=True,text=True).stdout
    assert axioms.count("[propext, Classical.choice, Quot.sound]") == 3 and "sorryAx" not in axioms, axioms
    run("lean",HERE/"PredictPublic.lean")
    cases = {}
    for name,(file,path) in originals.items():
        case = directory / name
        result = case / "package"
        shutil.copy2(file,result)
        argv = ["--set-rpath",path,"package"]
        cmd = subprocess.run([native,*argv],cwd=case,env=native_env,capture_output=True)
        predicted = sha(case/"offer") if (case/"offer").exists() else None
        export = None
        if predicted:
            assert cmd.returncode == 0 and sha(result) == predicted
            export = (case/"source-export").read_text()
            assert export == (case/"published-export").read_text()
        refused = (case / "refusal").exists()
        if refused:
            assert predicted is None and cmd.returncode == 1 and sha(result)==sha(file)
        cases[name] = dict(input=sha(file),symbol=(case/"symbol").read_text(),operand_bytes=len(path.encode()),operand=sha(case/"request"),
                           offer=predicted,export=export,refusal=refused,exit=cmd.returncode,
                           emitted=sha(result),stderr=cmd.stderr.decode())
    assert cases["official"]["offer"] == FROZEN["cases"]["callback"]["sha256"]
    for name in ["alternate", "other_output_path", "version-one", "version-two"]:
        assert cases[name]["offer"] == cases[name]["emitted"] and cases[name]["exit"] == 0, cases[name]
    for name in ["empty", "repeated", "missing_symbol", "vexe-bfd"]:
        assert cases[name]["offer"] is None and not cases[name]["refusal"] and cases[name]["exit"] == 0, cases[name]
    for name in ["edge-2098", "utf8-2098"]:
        assert cases[name]["offer"] == cases[name]["emitted"], cases[name]
    for name in ["edge-2099", "utf8-2099", "long"]:
        assert cases[name]["refusal"] and cases[name]["stderr"] == "patchelf: no suitable startup DYNAMIC mapping\n", cases[name]
    return dict(cases=cases, module=sha(module), lines=len(module.read_bytes().splitlines()),
                bytes=module.stat().st_size, native=sha(native), axioms=axioms.splitlines(),
                inner=proof_inputs([*dependencies,build]), prior=sha(work/"Prior.lean"),
                predictor=sha(HERE/"PredictPublic.lean"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("build", type=Path, help="historical callback proof workspace with vexe-lld")
    parser.add_argument("dest", type=Path)
    parser.add_argument("--originals",type=Path,help="override linker fixture directory")
    parser.add_argument("--native",default=FROZEN["callback"],help="pin the expected native digest")
    parser.add_argument("--proof", action="store_true", help="check and execute the original-file publication theorem")
    parser.add_argument("--dependency", type=Path, action="append", default=[], help="additional historical proof module path")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-callback-file-") as temp:
        virgin=args.originals.resolve() if args.originals else (fixtures(Path(temp)/"fixtures") if args.proof else args.build.resolve())
        result=(file_proof(args.build.resolve(), Path(temp), [p.resolve() for p in args.dependency], virgin,args.native)
                if args.proof else controls(args.build.resolve(), Path(temp),virgin,args.native))
    args.dest.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
