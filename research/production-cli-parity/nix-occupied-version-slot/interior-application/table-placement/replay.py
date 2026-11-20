"""Run three existing Lean placements and observe the guest and its AT_PHDR before/after GNU strip."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "imports", "upstream", "cases", "work"):
    parser.add_argument("--"+name, type=Path, required=True)
args = parser.parse_args()
here = Path(__file__).resolve().parent
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
sdk = args.sdk.resolve()/"bin"
upstream = args.upstream.resolve()
env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"],
           LEAN_PATH=os.pathsep.join(map(str, [work, args.imports.resolve()])))
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()
def run(*argv, cwd=work):
    return subprocess.check_output(argv, cwd=cwd, env=env, text=True).strip()
fixtures = json.loads(args.cases.read_text())
previous = json.loads((here/"final.json").read_text())
known = {row["fixture"]: row for row in previous["cases"] if row["layout"] == "original" and not row["stripped"]}
for fixture in fixtures:
    if fixture["label"] in known:
        for role in ("original", "ordinary"):
            actual = digest(fixture[role])
            expected = known[fixture["label"]][role]
            if actual != expected:
                parser.error(f'{fixture["label"]} {role} SHA-256 {actual} differs from enrolled {expected}')
result = {"compiler":digest(sdk/"lean"), "upstream": digest(upstream),
          "strip":run("strip","--version").splitlines()[0], "modules":{}, "cases":[]}
for name in ["TableRoom", "FixedOrigin"]:
    source = here.parent/(name+".lean")
    obj = work/(name+".olean")
    imports = {Path(f).name:digest(f) for f in run("lean","--deps",source).splitlines()}
    run("lean","-DwarningAsError=true","-o",obj,source.name,cwd=source.parent)
    result["modules"][name] = {"source":digest(source), "object":digest(obj), "imports":imports}
run("leanchecker","FixedOrigin")
preload = work/"program_table.so"
run("cc","-Wall","-Wextra","-Werror","-fPIC","-shared",here/"program_table.c","-o",preload)
for fixture in fixtures:
    src = Path(fixture["original"]).resolve()
    ordinary = Path(fixture["ordinary"]).resolve()
    request = run(upstream,"--print-rpath",ordinary)
    data = src.read_bytes()
    lo, hi = fixture["gap"]
    assert 0 <= lo <= hi <= len(data)
    for label, flags in [("original",None),("ordinary",None),("compact",[]),
                         ("grown",["--keep-grown-table"]),("sourceTable",["--original-table"]),
                         ("upstream",None)]:
        dest = work/(fixture["label"]+"-"+label)
        if flags is not None:
            run("lean","--run",here.parent/"FixedOrigin.lean",*flags,src,request,ordinary,dest)
        elif label=="upstream":
            run(upstream,"--set-rpath",request,"--output",dest,src)
        else:
            shutil.copyfile(src if label=="original" else ordinary,dest)
        for stripped in (False, True):
            exe = dest
            if stripped:
                exe = dest.with_suffix(".stripped")
                run("strip","--strip-debug","-o",exe,dest)
            exe.chmod(0o755)
            guest = subprocess.run([exe,*fixture["argv"]], env=dict(env,LD_PRELOAD=str(preload)),
                                    text=True,capture_output=True)
            emitted = exe.read_bytes()
            assert hi <= len(emitted)
            result["cases"].append({"fixture":fixture["label"],"original":digest(src),
                "ordinary":digest(ordinary),"layout":label,"stripped":stripped,"output":digest(exe),
                "readPath":run(upstream,"--print-rpath",exe),"guestStatus":guest.returncode,
                "guest":guest.stdout.strip(),"loader":guest.stderr.strip().replace(str(exe),"OUTPUT"),
                "originalHole":fixture["gap"],"changedBytesInHole":sum(
                    a!=b for a,b in zip(data[lo:hi],emitted[lo:hi],strict=True))})
(work/"receipt.json").write_text(json.dumps(result,indent=2)+"\n")
