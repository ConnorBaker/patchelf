"""Run one frozen Automake case and re-open each edited executable."""
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
LEAN = "dcf73c108dd5898487b04e2fc040123352aae904"
SELECTED = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
SCRIPT = "verdef-relocate.sh"
LLD = Path("/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin")
FIXED = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "SEED": "2085591", "ITERS": "25"}

def run(argv, cwd, env, **kwargs):
    return subprocess.run(argv, cwd=cwd, env=env, capture_output=True, **kwargs)

def output(argv, cwd, env):
    result = run(argv, cwd, env, check=True)
    return result.stdout.decode()

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def read(exe, cwd, env, reader):
    tag = re.search(r"\(VERDEF\)\s+(0x[0-9a-f]+)", output(["readelf", "-dW", exe], cwd, env))
    section = re.search(r"\]\s+\.gnu\.version_d\s+\S+\s+([a-fA-F0-9]+)", output(["readelf", "-SW", exe], cwd, env))
    symbols = output(["readelf", "--dyn-syms", "-W", exe], cwd, env)
    assert tag and section and "exported_api@@MYAPP_1.0" in symbols
    call = output([exe], cwd, env)
    observed = run([exe], cwd, env | {"LD_PRELOAD":str(reader)}, check=True)
    assert observed.stdout == b"42" and observed.stderr == b"exported_api@MYAPP_1.0=42\n"
    verdef, address = int(tag[1], 16), int(section[1], 16)
    assert verdef == address and call == "42"
    return {"sha256": digest(exe), "DT_VERDEF": verdef, "section_address": address, "stdout":call, "versioned_lookup":observed.stderr.decode().strip()}

def report(work, native, expected_digest, env, profile):
    tests = work/"tests"
    result = run(["make", "-j1", "check", "TESTS="+SCRIPT, "PATCHELF="+str(native)], tests, env)
    trs = tests/(SCRIPT+".trs")
    raw = trs.read_text()
    verdict, = re.findall(r"^:test-result: (\w+)$", raw, re.M)
    assert (result.returncode, verdict) in [(0,"PASS"), (0,"SKIP"), (2,"FAIL")], result.stderr
    log = (tests/(SCRIPT+".log")).read_text()
    saved = work/profile
    saved.mkdir()
    trs.rename(saved/"script.trs")
    (tests/(SCRIPT+".log")).rename(saved/"script.log")
    scratch = tests/"scratch/verdef-relocate"
    original_dir = saved/"scratch/verdef-relocate"
    original_dir.mkdir(parents=True)
    for name in ("vexe.c","vexe.map"):
        shutil.copyfile(scratch/name, original_dir/name)
    rows = {}
    for exe in sorted(scratch.glob("vexe-*")):
        linker = exe.name.removeprefix("vexe-")
        flags = [] if linker == "default" else ["-fuse-ld="+linker]
        before = original_dir/exe.name
        run(["cc","-O0","-no-pie","-fno-pie",*flags,"-rdynamic","-Wl,--version-script=scratch/verdef-relocate/vexe.map","-o","scratch/verdef-relocate/"+exe.name,"scratch/verdef-relocate/vexe.c"], saved, env, check=True)
        source, emitted = read(before, tests, env, work/"version-reader.so"), read(exe, tests, env, work/"version-reader.so")
        path = output([native, "--print-rpath", exe], tests, env)
        rows[linker] = {"source":source, "edited":emitted, "moved":source["section_address"] != emitted["section_address"], "requested_path":path == "/lib/"+"r"*200+"\n"}
    assert digest(native) == expected_digest
    for linker, row in rows.items():
        same = f"linker '{linker}': .gnu.version_d not relocated" in log
        if same:
            assert not row["moved"] and row["requested_path"]
        if row["moved"]:
            assert row["requested_path"] and f"linker '{linker}': .gnu.version_d 0x" in log
    return {"make_status":result.returncode,"trs":raw,"script_observations":[line for line in log.splitlines() if line.startswith(("linker '","no available linker","patchelf:","PASS verdef","SKIP verdef","FAIL verdef"))], "linkers":rows}

def first_path_controls(work, native, env):
    tests = work/"tests"
    original = tests/"scratch/verdef-relocate"
    requested = "/lib/"+"r"*200
    rows = {}
    for label, flags, admits in (
        ("unchanged_flags",[],False),
        ("existing_runpath",["-Wl,-rpath,/short"],True),
        ("no_relro",["-Wl,-z,norelro"],False),
        ("both",["-Wl,-rpath,/short","-Wl,-z,norelro"],True),
    ):
        directory = work/"controls"/label/"scratch/verdef-relocate"
        directory.mkdir(parents=True)
        for name in ("vexe.c","vexe.map"):
            shutil.copyfile(original/name,directory/name)
        base = directory.parents[1]
        exe = directory/"vexe-lld"
        run(["cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic",
             "-Wl,--version-script=scratch/verdef-relocate/vexe.map",*flags,
             "-o","scratch/verdef-relocate/vexe-lld","scratch/verdef-relocate/vexe.c"],base,env,check=True)
        before = read(exe,base,env,work/"version-reader.so")
        result = run([native,"--set-rpath",requested,exe],base,env)
        after = read(exe,base,env,work/"version-reader.so")
        rpath = output([native,"--print-rpath",exe],base,env).rstrip("\n")
        assert result.returncode == (0 if admits else 1)
        assert rpath == (requested if admits else "")
        if not admits:
            assert before == after and result.stderr == b"patchelf: no suitable startup DYNAMIC mapping\n"
        rows[label] = {"flags":flags, "source":before, "published":after,"set_status":result.returncode,
                       "stderr":result.stderr.decode(),"requested_path":rpath==requested}
    return rows

def experiment(work):
    data = subprocess.check_output(["git","-C",REPO,"archive",UPSTREAM])
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(work, filter="data")
    # GCC debug paths affect the executable digest. Normalize only that path.
    cfg = ["./configure", "CXXFLAGS=-g -O2 -ffile-prefix-map="+str(work)+"=."]
    for argv in (["./bootstrap.sh"], cfg, ["make","-j4"]):
        run(argv, work, FIXED, check=True)
    run(["cc","-Wall","-Wextra","-Werror","-shared","-fPIC","-o","version-reader.so",HERE/"version-reader.c","-ldl"], work, FIXED, check=True)
    cpp = work/"src/patchelf"
    lean = REPO/"editor/.lake/build/bin/patchelf"
    assert digest(lean) == SELECTED
    receipt = {"upstream":UPSTREAM, "lean_source":LEAN, "cpp_sha256":digest(cpp), "lean_sha256":digest(lean), "script_sha256":digest(work/"tests"/SCRIPT), "fixed_environment":FIXED, "machine":os.uname().machine, "cc":output(["cc","--version"],work,FIXED).splitlines()[0],"profiles":{}}
    profiles = {"fixed":FIXED}
    if LLD.is_dir():
        profiles["lld"] = FIXED | {"PATH":FIXED["PATH"]+":"+str(LLD)}
        receipt["additional_linker"] = {"binary":str(LLD/"ld.lld"),"sha256":digest(LLD/"ld.lld"),"version":output([LLD/"ld.lld","--version"],work,FIXED).strip()}
    for name, env in profiles.items():
        for tool, native in [("cpp",cpp),("lean",lean)]:
            key = name+"-"+tool
            receipt["profiles"][key] = report(work, native, receipt[tool+"_sha256"], env, key)
    if "lld" in profiles:
        receipt["lean_first_path_controls"] = first_path_controls(work,lean,profiles["lld"])
        unchanged = receipt["lean_first_path_controls"]["unchanged_flags"]
        reference = receipt["profiles"]["lld-cpp"]["linkers"]["lld"]["source"]
        assert unchanged["source"] == reference
    return receipt

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-verdef-package-") as path:
        print(json.dumps(experiment(Path(path)),indent=2,sort_keys=True))
