"""Compile the image-sharing candidate, cost its complete native and compare public outcomes."""
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
JOINT = HERE.parent
common = runpy.run_path(str(JOINT/"build.py"))
ref = common["reference"]
h = ref["h"]
run = h["run"]
SHA = "321bfcbc49efb6731ba7a4b080e02c4bee8984581732316c6d9c98acfb498eaa"
source_hash = {"FirstRunpath.lean":"958969dbebf1fcd5821d190145b1abae2437980c895afddccf003a321b5caaa0",
               "entry.patch":"623ee6142fff9bea594a5a7737a5beb063fc0fb4f841079a34f9cd42ff83c82a"}

def build(work, coordinates=False):
    for file, sha in source_hash.items():
        assert ref["digest"](JOINT/file) == sha
    with tarfile.open(fileobj=io.BytesIO(run("git","archive",ref["release"],"editor",cwd=ref["ROOT"]).stdout)) as archive:
        archive.extractall(work,filter="data")
    editor = work/"editor"
    run("patch","-s","-p1","-i",JOINT/"entry.patch",cwd=editor)
    main = editor/"Main.lean"
    main.write_text(main.read_text().removeprefix("import Editor.FirstRunpath\n"))
    shutil.copyfile(JOINT/"FirstRunpath.lean",work/"FirstRunpath.lean")
    run("patch","-s","-p1","-i",HERE/"reader.patch",cwd=work)
    dynamic = editor/"Editor/Dynamic.lean"
    with dynamic.open("a") as out:
        out.write("\n"+(work/"FirstRunpath.lean").read_text())
    if coordinates:
        run("patch","-s","-p1","-i",HERE/"coordinates.patch",cwd=editor)
    env = os.environ | {"PATH":str(h["SDK"])+":"+os.environ["PATH"]}
    result = subprocess.run(["lake","build","patchelf"],cwd=editor,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = result.stdout.decode()
    warnings=set(re.findall(r"^warning: (.*)$",log,re.M))
    if result.returncode or warnings != {"Editor/StringPool.lean:113:38: `if_true` has been deprecated: Use `ite_true` instead",
                                         "Editor/Stack.lean:59:31: `dif_neg` has been deprecated: Use `dite_eq_right` instead"}:
        raise RuntimeError(log)
    return editor/".lake/build/bin/patchelf"

def check(work, base, new, base_cost=None):
    assert ref["digest"](base) == SHA
    fixture = work/"fixtures"
    fixture.mkdir()
    h["sources"](fixture)
    src = fixture/"vexe-lld"
    selected = ref["ROOT"]/"editor/.lake/build/bin/patchelf"
    extra = work/"existing-path"
    c=work/"earlier.c"
    c.write_text("int main(void){return 0;}\n")
    run("cc","-Wl,--enable-new-dtags,-rpath,/old/provider/path",c,"-o",extra)
    cases = {"joint":(src,[],ref["path"]), "joint-print":(src,["--print-rpath"],ref["path"]),
             "both-refuse":(src,[],"/lib/"+"r"*3000), "earlier":(extra,[],"/lib/current"),
             "earlier-print":(extra,["--print-rpath"],"/lib/current")}
    report = {}
    for name,(original,options,request) in cases.items():
        outcomes = {}
        for label,exe in [("selected",selected),("joint",base),("shared",new)]:
            out = work/"out"
            out.write_bytes(b"existing destination")
            result = run(exe,*options,"--set-rpath",request,"--output",out,original,check=False)
            outcomes[label] = [result.returncode,result.stdout.decode(),result.stderr.decode(),ref["digest"](out)]
        assert outcomes["joint"] == outcomes["shared"], name
        if name.startswith("earlier"):
            assert outcomes["selected"] == outcomes["joint"] and outcomes["selected"][0] == 0
        elif name == "both-refuse":
            assert outcomes["selected"] == outcomes["joint"] and outcomes["selected"][0] == 1
            assert out.read_bytes() == b"existing destination"
        else:
            assert outcomes["selected"][0] == 1 and outcomes["joint"][0] == 0
        report[name] = {"original":ref["digest"](original),"argv_prefix":options,
                        "path":request,"outcomes":outcomes}
    sdk = h["SDK"]
    view = work/"OldPlacement.lean"
    view.write_text((new.parents[3]/"Editor/Dynamic.lean").read_text()+"\n"+(HERE/"Placement.lean").read_text())
    env = os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":str(new.parents[1]/"lib/lean")}
    placement = run(sdk/"lean","-DwarningAsError=true","--run",view,src,ref["path"],env=env)
    assert placement.stdout.startswith(b"(false,"),placement
    return {"sources":source_hash,"selected":ref["native_cost"](selected),"joint":base_cost or ref["native_cost"](base),
            "candidate":ref["native_cost"](new),"ordinary_cases":report,"beforeLoad":placement.stdout.decode().strip()}


def replay(work, base, new, base_cost=None):
    cases = work/"ordinary"
    cases.mkdir()
    report = check(cases,base,new,base_cost)
    official = work/"official"
    official.mkdir()
    evidence = common["check"](official,new)
    fields = ["original","emitted","verdef","script","page_bytes_file_offset_va_value_protected","both_refuse"]
    report["upstream"] = {k:evidence[k] for k in fields}
    shrink = work/"shrink"
    shrink.mkdir()
    report["retained_shrink"] = ref["retained_shrink"](shrink,new)
    align = runpy.run_path(str(JOINT/"alignment/check.py"))["check"](new,False)
    expected = json.loads((JOINT/"alignment/corrected.json").read_text())
    assert expected["native"] == SHA and align["cases"] == expected["cases"]
    report["alignment"] = align
    report["changes"] = {f:ref["digest"](HERE/f) for f in ["reader.patch","coordinates.patch","Placement.lean"]}
    return report


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("joint",type=Path)
    parser.add_argument("--coordinates",action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-reader-reuse-") as temp:
        work=Path(temp)
        native=build(work,args.coordinates)
        print(json.dumps(replay(work,args.joint.resolve(),native),indent=2))
