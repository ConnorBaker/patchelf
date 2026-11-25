"""Test two search orders on the same relocated installation."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
builder = runpy.run_path(str(HERE / "build.py"))
joint, source = builder["joint"], builder["source"]
moved, installed = joint["moved"], joint["installed"]
run, image = moved.run, source["h"]["image"]


def trial(exe, original, out, request, flags, prior_path=""):
    out.write_bytes(b"existing destination")
    proc = run(exe, *flags, "--output", out, original, check=False)
    assert proc.stdout == ((prior_path+"\n").encode() if "--print-rpath" in flags else b"")
    if proc.returncode:
        assert proc.returncode == 1 and out.read_bytes() == b"existing destination"
        return {"error": proc.stderr.decode().strip()}
    assert not proc.stderr and run(exe, "--print-rpath", out).stdout == (request+"\n").encode()
    tags, pool, *_ = image(out.read_bytes())
    tag, = [t for t in (15,29) if t in tags]
    assert tag == (15 if "--force-rpath" in flags else 29)
    assert pool[tags[tag]:].split(b"\0",1)[0] == request.encode()
    out.chmod(0o755)
    return {"tag": tag, "file": moved.sha(out)}


def insert(exe, original, out, request, force):
    calls = [trial(exe, original, out, request, [*(["--force-rpath"] if force else []),
             *(["--print-rpath"] if printed else []), *page, op, request])
             for printed in (False, True) for page in ([], ["--page-size","65536"])
             for op in ("--set-rpath", "--add-rpath")]
    assert calls == [calls[0]]*len(calls) and "tag" in calls[0]
    return calls[0]


def check(w, exe):
    moved.build(w)
    installed.installed(w, {"lean": moved.LEAN, "upstream": w/"upstream"}, moved.OLD, moved.REQUESTED, moved.live, moved.write)
    run("cc", "-shared", "-fPIC", "-Wall", "-Werror", source["PRIOR"] / "readers/arrays.c", "-o", w/"arrays.so")
    selected = source["ROOT"]/"editor/.lake/build/bin/patchelf"
    record = {"native": source["native_cost"](exe), "upstream": moved.sha(w/"upstream"),
              "selected": moved.sha(selected), "official": {}, "package": {}, "controls": {}}
    output = w/"edited"
    for force in (False,True):
        role = "rpath" if force else "runpath"
        original = w/"vexe"
        official = insert(exe, original, output, source["path"], force)
        shutil.copyfile(output, w/("official-"+role))
        before, after = (joint["observations"](w,original,f,moved.FIXED) for f in [original,output])
        joint["retained"](before, after, True)
        assert after["stdout"] == "42"
        v1,v2 = moved.versions(original),moved.versions(output)
        assert v1 != v2
        record["official"][role] = official | {"source":moved.sha(original),"debug":after["debug"],"verdef":[v1,v2]}
        for label, flags in [("page-4096", ["--page-size","4096"]),("keep", ["--no-clobber-old-sections"]),
                             ("overlong", [])]:
            path = "/lib/"+"r"*3000 if label=="overlong" else source["path"]
            argv = (["--force-rpath"] if force else []) + flags + ["--set-rpath",path]
            got = trial(exe,original,output,path,argv)
            assert "error" in got and got == trial(selected,original,output,path,argv)
            record["controls"][role+"-"+label] = got
        request = moved.REQUESTED
        flags = (["--force-rpath"] if force else []) + ["--set-rpath",request]
        old = w/"zlib-existing"
        prior = trial(selected,old,output,request,flags,moved.OLD)
        assert trial(exe,old,output,request,flags,moved.OLD) == prior
        record["controls"][role+"-existing"] = prior
        for label, editor in [("upstream", w/"upstream"), ("candidate", exe)]:
            record["package"][label+"-"+role] = package_case(w,editor,label+"-"+role,force,label=="candidate")
    record["role_byte"] = {}
    for label, modern, legacy in [
        ("official", w/"official-runpath", w/"official-rpath"),
        ("zlib", w/"candidate-runpath-moved/bin/app", w/"candidate-rpath-moved/bin/app")]:
        a, b = modern.read_bytes(), legacy.read_bytes()
        assert len(a) == len(b)
        index, = [i for i,(x,y) in enumerate(zip(a,b)) if x != y]
        _,_,ps,_ = source["h"]["directory"](a)
        owner, = [p for _,p in ps if p[0] == 2]
        assert owner[2] <= index < owner[2]+owner[5] and (index-owner[2]) % 16 == 0
        assert a[index] == 29 and b[index] == 15
        record["role_byte"][label] = index
    record["providers"] = {d:moved.sha(w/"installed"/d/installed.SONAME) for d in ("old","lib")}
    return record


def package_case(w, exe, label, force, same_debug):
    pack = w/label
    shutil.copytree(w/"installed",pack)
    (pack/"bin").mkdir()
    original = pack/"bin/original"
    shutil.copy2(w/"zlib-first",original)
    out = pack/"bin/app"
    observed = insert(exe,original,out,moved.REQUESTED,force)
    relocated = pack.with_name(pack.name+"-moved")
    pack.rename(relocated)
    original, out = (relocated/"bin"/n for n in ("original","app"))
    env = moved.FIXED | {"LD_LIBRARY_PATH":str(relocated/"old")}
    before = joint["observations"](w,original,original,env)
    after = joint["observations"](w,original,out,env)
    if same_debug:
        joint["retained"](before, after, True)
    bound = joint["package"]["bindings"]
    assert bound(original,relocated/"old",env)["stdout"] == "42 1.3 relocated package\n"
    both = bound(out,relocated/("lib" if force else "old"),env)
    assert both["stdout"] == ("42 1.3.2" if force else "42 1.3")+" relocated package\n"
    ordinary = bound(out,relocated/"lib",moved.FIXED)
    assert ordinary["stdout"] == "42 1.3.2 relocated package\n"
    old = relocated/"old"/installed.SONAME
    hidden = old.with_suffix(".withdrawn")
    old.rename(hidden)
    assert bound(out,relocated/"lib",env)["stdout"] == ordinary["stdout"]
    hidden.rename(old)
    (relocated/"lib"/installed.SONAME).unlink()
    assert bound(out,relocated/"old",env)["stdout"] == "42 1.3 relocated package\n"
    missing = run(out,env=moved.FIXED,check=False)
    assert missing.returncode == 127 and installed.SONAME.encode() in missing.stderr
    return observed | {"source":moved.sha(original),"uncontested":ordinary,"both":both,
                       "fixed_debug":before["debug"],"active_debug":after["debug"],
                       "same_live_debug":bool(after["same_debug"]),"withdrawn_no_alternative":missing.returncode}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path, nargs="?")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-role-comparison-") as tmp:
        w = Path(tmp)
        exe = args.native.resolve(strict=True) if args.native else builder["build"](w)
        print(json.dumps(check(w,exe),indent=2))
