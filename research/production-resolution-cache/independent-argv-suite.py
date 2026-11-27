"""Compare the frozen native editor's argv, bytes and Automake results on identical originals."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

build = runpy.run_path(str(Path(__file__).with_name("independent-argv.py")))
UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
OLD = b"/old/01234567890123456789"
NEW = b"/new/\xfe"


def raw_arguments(work, baseline, candidate):
    src = work/os.fsdecode(b"source-\xfe.so")
    dest = work/os.fsdecode(b"output-\xff.so")
    subprocess.run(["cc","-shared","-fPIC","-Wl,--build-id=sha1",b"-Wl,-rpath,"+OLD,"-x","c","-","-o",src],
                   input=b"int answer(void) { return 42; }\n",check=True)
    before = src.read_bytes()
    arg = work/os.fsdecode(b"argument-\xfd")
    arg.write_bytes(NEW)
    new_arg = b"@"+os.fsencode(arg)
    cases = [
        ("print",[],OLD), ("noop",[b"--set-rpath",OLD],OLD),
        ("raw",[b"--set-rpath",NEW],NEW), ("file",[b"--set-rpath",new_arg],NEW),
        ("too_long",[b"--set-rpath",b"X"*65536],None),
        ("add_conflict",[b"--set-rpath",NEW,b"--add-rpath",b"Y"],None),
    ]
    for case,op,value in cases:
        results = []
        for exe in (baseline,candidate):
            dest.write_bytes(b"sentinel")
            result = subprocess.run([exe,"--print-rpath",*op,"--output",dest,src],capture_output=True)
            output = dest.read_bytes()
            assert src.read_bytes() == before and result.stdout == (b"" if case == "add_conflict" else OLD+b"\n")
            if value is None:
                assert result.returncode != 0 and output == b"sentinel"
            else:
                assert result.returncode == 0 and not result.stderr
                assert subprocess.check_output([exe,"--print-rpath",dest]) == value+b"\n"
                if value == OLD:
                    assert output == before
            results.append((result.returncode,result.stdout,result.stderr,output))
        assert results[0] == results[1], case
    return [c[0] for c in cases]


def fallback_phases(work, baseline, candidate, cached):
    original = cached.read_bytes()
    old = subprocess.check_output([baseline,"--print-rpath",cached])
    dest = work/os.fsdecode(b"cached-out-\xff.so")
    def edit(exe, following):
        dest.write_bytes(b"sentinel")
        result = subprocess.run([exe,"--set-rpath",NEW,"--print-rpath",*following,
                                 "--output",dest,cached],capture_output=True)
        assert cached.read_bytes() == original and result.stdout == old
        return result
    earlier = edit(baseline,[])
    assert earlier.returncode and b"search path" in earlier.stderr and dest.read_bytes() == b"sentinel"
    assert edit(candidate,[]).returncode == 0
    assert subprocess.check_output([candidate,"--print-rpath",dest]) == NEW+b"\n"
    assert b".note.nixos.ldcache" not in subprocess.check_output(["readelf","-SW",dest])
    late = edit(candidate,["--add-needed",b"Z"*65536])
    assert late.returncode and b"addition" in late.stderr and dest.read_bytes() == b"sentinel"
    subscribers = runpy.run_path(str(Path(__file__).with_name("dedicated-subscriber.py")))
    package = subscribers["p"]
    note = dict(package["fixture"]["sections"](original))[package["CACHE"].encode()]
    reads = []
    for offset,typed in [(12,True),(18,True),(12,False)]:
        marked = work/"subscriber.so"
        marked.write_bytes(subscribers["move_object"](original,note[3]+offset,typed))
        call = lambda f: int(subprocess.check_output([cached.parent/"call",f,"declared"]))
        old_byte = call(marked)
        dest.write_bytes(b"sentinel")
        result = subprocess.run([candidate,"--print-rpath","--set-rpath",NEW,"--output",dest,marked],
                                capture_output=True)
        assert result.stdout == old and (result.returncode == 0) == (not typed or old_byte == 0)
        if result.returncode:
            assert b"search path" in result.stderr and dest.read_bytes() == b"sentinel"
        else:
            assert call(dest) == 0
        reads.append(dict(offset=offset,declared=typed,old=old_byte,after=0 if not result.returncode else None))
    return dict(raw_set=True,late_add_refusal=True,byte_subscribers=reads)


def suite(tree, exe):
    target = tree/"src/patchelf"
    if not target.samefile(exe):
        shutil.copy2(exe,target)
    tests = tree/"tests"
    for trs in tests.glob("*.trs"):
        trs.unlink()
    result = subprocess.run(["make","-C",tests,"-j4","check"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    text = result.stdout.decode(errors="replace")
    totals = {k:int(v) for k,v in re.findall(r"^# (TOTAL|PASS|FAIL|SKIP|ERROR):\s*(\d+)",text,re.M)}
    scripts = {p.name.removesuffix(".trs"):p.read_text().splitlines()[0].split()[-1] for p in tests.glob("*.trs")}
    assert totals["TOTAL"] == 75 and totals["ERROR"] == 0 and len(scripts) == 74, text[-2000:]
    assert (result.returncode == 0) == (totals["FAIL"] == 0)
    fixtures = {name:build["digest"](tests/name) for name in ("main","main-no-pie-rpath","libfoo.so","libbar.so")}
    return dict(sha256=build["digest"](exe),totals=totals,scripts=scripts,fixture_sha256=fixtures)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ["baseline","candidate","upstream_repo","receipt"]:
        ap.add_argument(key,type=Path)
    ap.add_argument("--cached",type=Path,help="the dedicated cached package produced by independent-extents.py")
    ap.add_argument("--maintained",type=Path,help="unmodified public entry compiled with the candidate libraries")
    args = ap.parse_args()
    with TemporaryDirectory(prefix="elf-argv-suite-") as tmp:
        work = Path(tmp)
        tree = work/"up"
        build["archive"](args.upstream_repo,UPSTREAM,tree)
        for cmd in [["sh","bootstrap.sh"],["./configure","CXXFLAGS=-g -O2 -ffile-prefix-map="+str(tree)+"=."],
                    ["make","-C","src","-j4"]]:
            subprocess.run(cmd,cwd=tree,check=True,stdout=subprocess.DEVNULL)
        ref = work/"upstream"
        shutil.copy2(tree/"src/patchelf",ref)
        tools = {"upstream":ref,"baseline":args.baseline}
        if args.maintained:
            tools["maintained"] = args.maintained
        tools["candidate"] = args.candidate
        roles = {k:suite(tree,x) for k,x in tools.items()}
        old,new = (roles[k]["scripts"] for k in ("baseline","candidate"))
        diffs = {s:[old[s],new[s]] for s in old if old[s] != new[s]}
        fixtures = roles["upstream"]["fixture_sha256"]
        assert all(role["fixture_sha256"] == fixtures for role in roles.values())
        receipt = dict(upstream_source=UPSTREAM,fixture_path_bytes=len(os.fsencode(tree/"tests")),
                       fixture_sha256=fixtures,results=roles,script_changes=diffs,
                       raw_byte_cases=raw_arguments(work,args.baseline,args.candidate))
        if args.maintained:
            current = roles["maintained"]["scripts"]
            receipt["updated_library_changes"] = {s:[old[s],current[s]] for s in old if old[s] != current[s]}
            raw_arguments(work,args.baseline,args.maintained)
        if args.cached:
            receipt["fallback_phases"] = fallback_phases(work,args.baseline,args.candidate,args.cached)
        args.receipt.write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
        print({k:r["totals"] for k,r in roles.items()},diffs,receipt["raw_byte_cases"])
