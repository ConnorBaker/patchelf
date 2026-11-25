"""Run two actual public edits in both orders on the upstream versioned executable."""
import json
import re
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from pathlib import Path

HERE = Path(__file__).resolve().parent
fixture = runpy.run_path(str(HERE.parent / "replay.py"))
h, run, sha = (fixture[key] for key in ("h","run","sha"))


def observe(work, file, name):
    env = h["FIXED"] | {"LD_PRELOAD":f"{work}/renamed.so:{work}/bounded.so",
                        "RENAMED_EXPORT":name, "ORIGINAL_DYNAMIC_ROOT":str(0x220940)}
    guest = subprocess.run([file],env=env,capture_output=True)
    listing = run("readelf","-dW",file).stdout.decode()
    path = re.findall(r"\(RUNPATH\).*\[(.*)\]",listing)
    bound = re.findall(r"bounded path \[(.*?)\]",guest.stderr.decode())
    return dict(sha256=sha(file), status=guest.returncode, result=guest.stdout.decode().splitlines(),
                runpath=path, compiled_path=bound)


def compare(work, editors):
    src = work/"vexe-lld"
    assert sha(src) == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    first = fixture["ROOT"]/"research/denotation/first-runpath"
    for probe in [HERE/"renamed.c",first/"bounded.c"]:
        run("cc","-Wall","-Werror","-shared","-fPIC",probe,"-ldl","-o",work/(probe.stem+".so"))
    cases = {}
    files = {}
    for new in ["portable_api","portable_package_api"]:
        (work/"names").write_text("exported_api "+new+"\n")
        rename = ["--rename-dynamic-symbols","names"]
        path = ["--set-rpath",h["REQUEST"]]
        plans = dict(path=[path], rename=[rename], path_then_rename=[path,rename],
                     rename_then_path=[rename,path], joint=[path+rename],
                     reverse_argv=[rename+path], printed=[["--print-rpath","--print-needed"]+path+rename])
        for label,editor in editors.items():
            for schedule,actions in plans.items():
                file = work/"subject"
                shutil.copy2(src,file)
                steps = []
                for argv in actions:
                    result = subprocess.run([editor,*argv,"subject"],cwd=work,capture_output=True,env=h["FIXED"])
                    state = observe(work,file,new)
                    assert state["status"] == 0 and state["result"][-1] == "42"
                    key = state.pop("sha256")
                    # The same file may be probed for two different proposed names.
                    identifier = new+"/"+key
                    if identifier in files:
                        assert state == files[identifier]
                    files[identifier] = state
                    steps.append(dict(code=result.returncode,stdout=result.stdout.decode(),stderr=result.stderr.decode(),
                                      file=key))
                    if result.returncode:
                        break
                cases["/".join([label,new,schedule])] = steps
    for new in ["portable_api","portable_package_api"]:
        for label in editors:
            def last(test):
                return cases["/".join([label,new,test])][-1]
            assert last("joint")["file"] == last("reverse_argv")["file"] == last("printed")["file"]
            if label == "selected":
                assert last("printed")["stdout"] == "\n" and last("joint")["code"] == 1
                continue
            assert last("printed")["stdout"] == "\nlibc.so.6\n" and last("joint")["code"] == 0
            for order in ["joint","path_then_rename","rename_then_path"]:
                state = files[new+"/"+last(order)["file"]]
                assert state["runpath"] == [h["REQUEST"]]
                assert state["result"][:-1] == ["exported_api@MYAPP_1.0=-1","exported_api@MYAPP_2.0=-1",
                                                 new+"@MYAPP_1.0=42",new+"@MYAPP_2.0=-1"]
                assert state["compiled_path"] == ([h["REQUEST"]] if label != "upstream" else ["<absent>"])
    return dict(original=sha(src),natives={k:sha(v) for k,v in editors.items()},cases=cases,files=files)


if __name__ == "__main__":
    source = runpy.run_path(str(HERE.parent/"same-file.py"))
    with TemporaryDirectory(prefix="patchelf-version-sequence-") as scratch:
        w = Path(scratch)
        h["sources"](w)
        if len(sys.argv) == 1:
            package = source["joint"]["package"]
            native = package["build_pinned"](w,source["joint"]["pin"]["source"])
            for name in ("elf.h","patchelf.h","patchelf.cc"):
                (w/name).write_bytes(run("git","-C",fixture["ROOT"],"show",h["SHA"]+":src/"+name).stdout)
            run("c++","-std=c++17","-O1","patchelf.cc","-o","upstream",cwd=w)
            editors = dict(callback=native,upstream=w/"upstream",selected=fixture["ROOT"]/"editor/.lake/build/bin/patchelf")
        else:
            editors = {k:Path(arg).resolve(strict=True) for k,arg in zip(("callback","upstream","selected","current","factored","roles")[:len(sys.argv)-1],sys.argv[1:],strict=True)}
        pin = json.loads((HERE.parent/"same-file.json").read_text())
        pin.update(current="a4e6e50c20cf81e92aaa88f82e66fd6ed9f4215e07a55f542fcbfcaa9ed42735",
                   factored="814bd8f8806a8f78a758756afaa3bd4afbddc1449f575250a6b85ce5d626d889",
                   roles="d814a85538017647e37451cacb8589df45725baa8f814d1d05ec93db1c6650b3")
        assert all(sha(binary)==pin[role] for role,binary in editors.items())
        print(json.dumps(compare(w,editors),indent=2))
