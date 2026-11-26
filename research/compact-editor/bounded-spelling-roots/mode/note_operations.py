"""Cross-operation controls on the two shared source files in mapped-note.py."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[3] / "theory"
FIXTURE = runpy.run_path(str(HERE/"mapped-note.py"))
PROBE = """import ElfTheory.CachedReplacement
open ElfTheory Editor
def main : List String → IO UInt32
  | src :: renamed :: files => do
    let read := IO.FS.readBinFile
    let old ← read src
    let sub := fun (n : ByteArray) => if n == "libdep.so".toUTF8 then "NixOS".toUTF8 else n
    let out ← read renamed
    unless !(ResolutionNote.marked old) && Replacement.edit? old sub == some out do return 1
    let some l := VersionOwners.route old | return 1
    let [slot] := l.slots | return 1
    let some i := Word.read old slot | return 1
    let pos := l.pool.pos+i
    unless (Editor.StringPool.lookup old pos).toOption == some "libdep.so".toUTF8 &&
           (Editor.StringPool.lookup out pos).toOption == some "NixOS".toUTF8 do return 1
    for p in src :: renamed :: files do
      let views ← IO.ofExcept (ResolutionNote.inspect (← read p))
      unless views.named == none && views.runtime.isEmpty do return 1
    return 0
  | _ => return 2
"""


def cross_operations(directory, files, tool):
    probe = directory/"InspectOperations.lean"
    probe.write_text(PROBE)
    cases = [
        (["--set-soname","NixOS"], "NixOS", "NopeX", "libdep.so"),
        (["--replace-needed","libdep.so","NixOS"], "libcombined.so", "NopeX", "NixOS"),
        (["--add-rpath","NixOS"], "libcombined.so", "NopeX:NixOS", "libdep.so"),
        (["--force-rpath","--add-rpath","NixOS"], "libcombined.so", "NopeX:NixOS", "libdep.so")]
    run = lambda args, **kw: subprocess.check_output(args, text=True, **kw)
    for key, src in files.items():
        original = src.read_bytes()
        note = FIXTURE["read_note"](src)
        outputs = []
        for i, (argv,soname,path,needed) in enumerate(cases):
            dest = directory/f"{key}-{i}"
            run([tool,*argv,"--output",dest,src])
            assert run([tool,"--print-soname","--print-rpath","--print-needed",dest]).splitlines() == [soname,path,needed]
            assert f"File: {needed} " in run(["readelf","-VW",dest])
            assert FIXTURE["read_note"](dest) == note
            assert src.read_bytes() == original
            outputs.append(dest)
        run(["lake","env","lean","--run",probe,src,outputs[1],*outputs],cwd=THEORY)
        print(f"{key}: 4 changed files, original note fields retained, named and runtime cache absent")


def install_providers(directory, definitions):
    providers = directory/"versions"
    providers.mkdir()
    script = directory/"versions.map"
    script.write_text("V1 { global: dep; local: *; };\n")
    for name, value in definitions:
        subprocess.run(["cc","-shared","-fPIC","-nostdlib",f"-Wl,-soname,{name}",
                        f"-Wl,--version-script={script}","-x","c","-","-o",providers/name],
                       input=f"int dep(void) {{ return {value}; }}".encode(),check=True)


def dependency_alias(directory, tool, overlap_owner):
    """The runtime NEEDED and GNU version owner name the same installed provider."""
    install_providers(directory, [("NopeX",31),("NixOS",79)])
    def guest(path):
        code = "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())"
        return int(subprocess.check_output([sys.executable,"-c",code,path],cwd="/",env={}))
    for key, src in FIXTURE["sources"](directory,dependency_owner=True).items():
        out = directory/f"renamed-{key}.so"
        before = FIXTURE["read_note"](src)
        if key == "overlap" and overlap_owner == before[1]:
            witness = subprocess.run(["lake","env","lean","--run","tests/CachedReplacementSource.lean",
                                      "--unmarked",src,"NopeX","NixOS"],cwd=THEORY,capture_output=True)
            assert witness.returncode == 1 and b"a NOTE reader can observe a writable original byte" in witness.stdout
        assert guest(src) == 65
        subprocess.run([tool,"--replace-needed","NopeX","NixOS","--output",out,src],check=True)
        for path, expected in [(src,"NopeX"),(out,"NixOS")]:
            assert subprocess.check_output([tool,"--print-needed",path],text=True) == expected+"\n"
            assert f"File: {expected} " in subprocess.check_output(["readelf","-VW",path],text=True)
        assert guest(out) == 113
        after = FIXTURE["read_note"](out)
        expected = (before[0], overlap_owner, before[2]) if key == "overlap" else before
        assert after == expected, (key,before,after,expected)
        print(f"{key}: versioned provider 65 -> 113, note owner {before[1]!r} -> {after[1]!r}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--theory",type=Path,default=THEORY/".lake/build/bin/patchelf-theory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--expect-prior-note", action="store_const", dest="overlap_owner", const=b"NixOS\0")
    mode.add_argument("--expect-cache-only", action="store_const", dest="overlap_owner", const=b"NNixOS")
    parser.set_defaults(overlap_owner=b"NopeX\0")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-note-operations-") as tmp:
        work = Path(tmp)
        tool = args.theory.resolve()
        cross_operations(work,FIXTURE["sources"](work),tool)
        dependency_alias(work,tool,args.overlap_owner)
