"""Execute the public, pure, in-process loader and alternative-construction comparisons."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from fixtures import build

HERE = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
for key in ["work", "editor", "prior", "lean", "library"]:
    p.add_argument("--" + key, type=Path, required=True)
a = p.parse_args()
work, editor, prior, lean, lib = [v.resolve() for v in vars(a).values()]
work.mkdir(parents=True, exist_ok=False)
assert platform.machine() == "aarch64" and os.sysconf("SC_PAGE_SIZE") == 4096
env = dict(os.environ, LEAN_PATH=os.pathsep.join([
    str(lib / ".lake/build/lib/lean"), str(lib / ".lake/packages/Cli/.lake/build/lib/lean")]))
def run(*args):
    return subprocess.run(args, cwd=work, env=env, check=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True).stdout
def digest(f):
    return hashlib.sha256((work / f).read_bytes()).hexdigest()
def guest(f):
    return run("./app", "./" + f).strip()
def edit(exe, f, target, *flags):
    return run(exe, *flags, "--remove-rpath", "--output", target, f)
sources = build(work)
records, pure_args, check_args, page_args = {}, [], [], []
for name in sources:
    src = name + ".so"
    new, old, mixed, pure, alt, repeat = [name + "-" + suffix + ".so" for suffix in
                                         ["public", "prior", "mixed", "pure", "advanced", "reissued"]]
    edit(prior, src, old)
    edit(editor, src, new)
    print_os = edit(editor, src, mixed, "--print-os-abi")
    assert run(editor, "--print-rpath", src).strip() and run(editor, "--print-rpath", new) == "\n"
    run(sys.executable, HERE / "advance.py", src, alt)
    assert run(editor, "--print-rpath", alt) == "\n"
    edit(editor, alt, repeat)
    assert digest(repeat) == digest(alt)
    before, after = guest(src), guest(new)
    changed = name in ["runtime-live", "page-shadow", "aligned-shadow"]
    assert (before.endswith("name=ion.so.1") and after.endswith("name=l-observed-version.so.1")) == changed
    if not changed:
        assert before.split(" name=")[-1] == after.split(" name=")[-1]
    assert guest(alt) == before and guest(mixed) == after
    records[name] = dict(source=digest(src), public=digest(new), prior=digest(old), before=before,
                         after=after, priorName=guest(old), mixed=digest(mixed), printOS=print_os.strip(),
                         advanced=digest(alt), advancedName=guest(alt), reissueIdentity=True)
    pure_args += [src, pure]
    check_args += [src, new, src, alt]
    if name.startswith("aligned"):
        page_args += [src, new, alt]
proof = run(lean, "-DwarningAsError=true", HERE / "NameFrame.lean")
def evaluate(file, args):
    return run(lean, "-DwarningAsError=true", "--run", HERE / file, *args)
pures = evaluate("Pure.lean", pure_args)
for name in sources:
    pure = name + "-pure.so"
    assert digest(pure) == records[name]["mixed"]
    records[name]["pureName"] = guest(pure)
role_results = evaluate("Check.lean", check_args)
pages = evaluate("PageNames.lean", page_args)
for file in page_args:
    rows = [line.split("\t") for line in pages.splitlines() if line.split("\t")[0] == file]
    assert {int(row[1]) for row in rows} == {4096,8192,16384,32768,65536}
    expected = "stub" if "same" in file else ("l-observed-version.so.1" if "public" in file else "ion.so.1")
    assert all(repr(expected)[1:-1] in row[-1] for row in rows)
report = dict(editor=digest(editor), prior=digest(prior), base=digest("base.so"),
              pageSize=os.sysconf("SC_PAGE_SIZE"), linker=run("ld","--version").splitlines()[0],
              libc=run("getconf","GNU_LIBC_VERSION").strip(), cases=records, pure=pures.splitlines(),
              linkedAndNominal=role_results.splitlines(), pageWorlds=pages.splitlines(), proof=proof.splitlines())
(work / "report.json").write_text(json.dumps(report, indent=2) + "\n")
