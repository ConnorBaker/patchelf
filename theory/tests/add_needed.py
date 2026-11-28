"""Observe dependency order by resolving one import from competing providers."""
import argparse
from pathlib import Path
import runpy
import struct
import shutil
import subprocess
from tempfile import TemporaryDirectory

from needed_version import upstream
from table_extent import ENV, run, tags


def exercise(tool, directory):
    directory.mkdir()
    original = directory/"main"
    def provider(name, result):
        run("cc","-nostdlib","-shared","-fPIC","-Wl,-soname,"+name,
            "-x","c","-","-o",directory/name,input=f"int answer(void){{return {result};}}".encode())
    provider("base.so",46)
    provider("bar.so",97)
    provider("a.so",81)
    run("cc","-fPIE","-pie","-Wl,-rpath,$ORIGIN,--spare-dynamic-tags=5",
        "-x","c","-","-L"+str(directory),"-l:base.so","-o",original,
        input=b"extern int answer(void); int main(void){return answer();}")
    bare = tags(original)[0]
    assert bare == [b"base.so", b"libc.so.6"]
    out = directory/"out"
    def loaded(file):
        return subprocess.run([file],capture_output=True,env=ENV | {"LD_BIND_NOW":"1"}).returncode
    assert loaded(original) == 46
    argument = directory/"argument"
    argument.write_bytes(b"bar.so")
    def edit(*args, source=original):
        printed = run(tool,"--print-needed",*args,"--output",out,source).stdout
        assert printed == b"".join(name+b"\n" for name in tags(source)[0])
        return tags(out)[0], loaded(out)
    assert edit("--add-needed","@"+str(argument)) == ([b"bar.so",*bare],97)
    first = out.read_bytes()
    quiet = run(tool,"--add-needed","bar.so","--output",out,original)
    assert quiet.stdout == b"" and out.read_bytes() == first
    (directory/"bar.so").rename(directory/"withheld")
    assert loaded(out) == 127 and loaded(original) == 46
    (directory/"withheld").rename(directory/"bar.so")
    added = directory/"added"
    shutil.copy2(out,added)
    assert edit("--remove-needed","bar.so",source=added) == (bare,46)
    assert edit("--add-needed","bar.so","--add-needed","a.so","--add-needed","bar.so") == ([b"a.so",b"bar.so",*bare],81)
    assert edit("--add-needed","base.so") == ([b"base.so",*bare],46)
    for opts in [("--add-needed","bar.so","--remove-needed","bar.so"),
                 ("--remove-needed","bar.so","--add-needed","bar.so")]:
        assert edit(*opts,source=added) == ([b"bar.so",*bare],97)


def cached_add(theory, suite, directory):
    """Use the private libraries and main from the upstream resolution-cache test."""
    tool = theory/".lake/build/bin/patchelf-theory"
    here = Path(__file__).resolve().parent
    readers = runpy.run_path(str(here.parents[1]/"research/production-resolution-cache/original-path-claims.py"))
    lib = directory/"libsC"
    lib.mkdir()
    for library in ("libfoo.so", "libbar.so"):
        shutil.copy2(suite/library, lib/library)
    before, source = directory/"before", directory/"cached"
    run(tool, "--set-rpath", str(lib), "--output", before, suite/"main")
    run(tool, "--build-resolution-cache", "--output", source, before)
    nominal, mapped = readers["nominal_readings"], readers["live_carriers"]
    original = nominal(before)
    assert nominal(source) == mapped(directory, lib, source) and nominal(source) != original
    def call(file):
        file.chmod(0o755)
        return subprocess.run([file], env=ENV, capture_output=True).returncode
    assert call(source) == 127
    fresh, out = directory/"added-bar", directory/"added"
    for src, requests, dest, code in [
        (source, ["libbar.so"], fresh, 46), (source, ["libfoo.so"], out, 127),
        (source, ["libbar.so", "libfoo.so", "libbar.so"], out, 46), (fresh, ["libbar.so"], out, 46),
    ]:
        if src == source:
            witness = run("lake", "env", "lean", "--run", theory/"tests/AdditionSource.lean", "--cached-add", src,
                          *requests, cwd=theory)
            assert witness.stdout.rstrip().endswith(b"false" if "libbar.so" in requests else b"true")
        flags = [arg for name in requests for arg in ("--add-needed",name)]
        old = tags(src)[0]
        run(tool, *flags, "--output", dest, src)
        quiet = dest.read_bytes()
        printed = run(tool, "--print-needed", *flags, "--output", dest, src).stdout
        assert printed.splitlines() == old and dest.read_bytes() == quiet
        assert tags(dest)[0] == [n.encode() for n in sorted(set(requests))] + old and call(dest) == code
        assert nominal(dest) == mapped(directory, lib, dest) == original
    bar, held = lib/"libbar.so", lib/"withheld.so"
    bar.rename(held)
    try:
        assert call(fresh) == 127
    finally:
        held.rename(bar)
    run(tool, "--build-resolution-cache", "--output", out, fresh)
    assert nominal(out) == mapped(directory, lib, out) and nominal(out) != original and call(out) == 46

    # A local object holds one DYNAMIC byte in the running main.
    raw, edited = source.read_bytes(), fresh.read_bytes()
    _, _, sections, _, row = readers["fields"](raw, str(lib).encode())
    dyn, = [s for s in sections if s[1] == 6]
    pos = next(i for i in range(dyn[4],dyn[4]+dyn[5]-1) if raw[i] != edited[i] and raw[i+1] == edited[i+1])
    main, = [int(r.split()[1],16) for r in run("readelf","-sW",source).stdout.splitlines() if r.split()[-1:] == [b"main"]]
    def peek(file, i):
        expr = f"p/x *(unsigned char *)((char*)&main + {dyn[3]+i-dyn[4]-main})"
        r = subprocess.run(["gdb","-q","-nx","-batch","-iex","set debuginfod enabled off",
                            "-ex","set disable-randomization off","-ex","start","-ex",expr,file],
                           env=ENV | {"LD_LIBRARY_PATH":str(lib)}, capture_output=True, check=True)
        return int(r.stdout.split(b"$1 = ")[-1].splitlines()[0],16)
    for i in [pos,pos+1]:
        case = directory/"observed"
        data = bytearray(raw)
        struct.pack_into("<HQQ",data,row+6,sections.index(dyn),dyn[3]+i-dyn[4],1)
        case.write_bytes(data)
        case.chmod(0o755)
        initial = peek(case,i)
        out.write_bytes(b"previous output")
        edit = subprocess.run([tool,"--add-needed","libbar.so","--output",out,case],env=ENV,capture_output=True)
        if i == pos:
            assert edit.returncode == 1 and out.read_bytes() == b"previous output"
        else:
            assert edit.returncode == 0 and call(out) == 46 and peek(out,i) == initial


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream-fixtures",type=Path,help="configured AArch64 GNU upstream tests directory")
    parser.add_argument("--theory",type=Path,default=Path(__file__).resolve().parents[1],
                        help="built Lean theory package for both executable and source check")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-add-") as temp:
        work = Path(temp)
        exercise(upstream(work),work/"reference")
        theory = args.theory.resolve()
        exercise(theory/".lake/build/bin/patchelf-theory",work/"lean")
        if args.upstream_fixtures:
            cached_add(theory,args.upstream_fixtures.resolve(),work)
