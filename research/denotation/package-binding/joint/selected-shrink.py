"""Test whether an original SHRINK meaning is attainable by the ordinary SET command."""
from pathlib import Path
import re
import runpy
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
P = runpy.run_path(str(HERE / "nix-libpng.py"))
cmd, env = P["cmd"], P["ENV"]
OBSOLETE = "/nix/store/0000000000000000000000000000000a-unused"


def compare(ref, tool, src, wanted, prefixes=None, refuses=False):
    """Independently specified target, upstream operation and two equivalent SET invocations."""
    oracle, out, printed = (src.parent / (src.name + s) for s in (".oracle", ".set", ".printed"))
    opts = [] if prefixes is None else ["--allowed-rpath-prefixes", prefixes]
    cmd(ref, "--shrink-rpath", *opts, "--output", oracle, src)
    assert cmd(ref, "--print-rpath", oracle).stdout == wanted + "\n"
    old = cmd(ref, "--print-rpath", src).stdout
    assert cmd(tool, "--print-rpath", src).stdout == old
    for file, flags in [(out, []), (printed, ["--print-rpath"])]:
        file.write_bytes(b"previous destination")
        result = cmd(tool, *flags, "--set-rpath", wanted, "--output", file, src, check=False)
        assert result.stdout == (old if flags else ""), result
        if refuses:
            assert result.returncode == 1 and file.read_bytes() == b"previous destination", result
        else:
            assert result.returncode == 0 and cmd(ref, "--print-rpath", file).stdout == wanted + "\n", result
            assert cmd(tool, "--print-rpath", file).stdout == wanted + "\n"
    assert out.read_bytes() == printed.read_bytes()
    return oracle, None if refuses else out


def official(work, suite, ref, tool):
    tests = suite / "tests"
    plain = work / "plain"
    plain.mkdir()
    for name in ("libbar.so", "libfoo.so"):
        shutil.copyfile(tests / name, plain / name)
    src = plain / "libbar.so"
    assert "/no-such-path" in cmd(ref, "--print-rpath", src).stdout
    for output in compare(ref, tool, src, ""):
        shutil.copyfile(output, src)
        result = cmd(tests / "main", cwd=plain, env=env | {"LD_LIBRARY_PATH":"."}, check=False)
        assert result.returncode == 46, result
    a, b, indirect = (work / n for n in ("libsA","libsB","indirect"))
    for d in (a, b, indirect):
        d.mkdir()
        shutil.copyfile(tests / "libbar.so", d / "libbar.so")
        if d != indirect:
            shutil.copyfile(tests / "libfoo.so", d / "libfoo.so")
    original = tests / "main"
    old = cmd(ref, "--print-rpath", original).stdout.rstrip("\n") or "/oops"
    for label, prepare in [("theory", tool), ("upstream", ref)]:
        base = work / (label + "-forced")
        cmd(prepare, "--force-rpath", "--set-rpath", f"{old}:{a}:{b}", "--output", base, original)
        base.chmod(0o755)
        assert cmd(base, cwd=work, check=False).returncode == 46
        for allow, direct in [(None, a), (a, a), (b, b)]:
            for result in compare(ref, tool, base, str(direct), f"{old}:{allow}" if allow else None):
                result.chmod(0o755)
                missing = cmd(result, cwd=work, check=False)
                assert missing.returncode == 127 and "libbar.so" in missing.stderr, missing
                probe = cmd(result, cwd=work, env=env | {"LD_LIBRARY_PATH":str(indirect), "LD_DEBUG":"bindings"}, check=False)
                assert probe.returncode == 46
                for symbol, provider in [("foo",direct/"libfoo.so"),("bar",indirect/"libbar.so")]:
                    assert re.search(r" to " + re.escape(str(provider)) + r" \[0\]: normal symbol ." + symbol + "'", probe.stderr)
    print("Official libbar returns 46. Prefix cases choose A, A and B. Conversion loses the indirect libbar.")


def png(work, ref, tool):
    (work / "notes.h").write_text(runpy.run_path(str(P["ROOT"] / "editor/tests/resolution_note.py"))["NOTES"])
    cmd("cc","-O2","-I", work, P["KIT"]/"png-reader.c","-ldl","-o",work/"reader")
    (work / "pixel").write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                              "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    source = P["SOURCE"]
    old, = P["fields"](source)["runpath"]
    stored = Path(old.split(":")[0]) / P["OLD"]
    for case in ("installed", "obsolete", "private", "legacy", "cached", "cached-obsolete"):
        d = work / case
        d.mkdir()
        src = d / "libpng.so"
        wanted = "$ORIGIN/lib" if case == "private" else old
        path = f"{OBSOLETE}:{wanted}" if case in ("private","obsolete","cached-obsolete") else wanted
        opts = ["--force-rpath"] if case == "legacy" else []
        cmd(ref,*opts,"--set-rpath",path,"--output",src,source)
        cached = case.startswith("cached")
        if cached:
            unmarked = src.rename(d / "unmarked.so")
            cmd(ref,"--build-resolution-cache","--output",src,unmarked)
        provider = stored
        if case == "private":
            provider = d / "lib" / P["OLD"]
            provider.parent.mkdir()
            shutil.copyfile(P["ALTERNATE"],provider)
        def observe(file, notes):
            if notes:
                lines = cmd(work/"reader",file,work/"pixel").stdout.splitlines()
                assert len([l for l in lines if l.startswith("cache ")]) == 1
                assert "pixel 112233ff" in lines and "zlib 1.3.2" in lines
                assert Path(next(l[9:] for l in lines if l.startswith("provider "))).samefile(provider)
            else:
                P["observe"](work,file,provider)
            assert P["fields"](file)["cache_section"] == notes
        observe(src,cached)
        oracle, out = compare(ref,tool,src,wanted,refuses=(case == "cached-obsolete"))
        for file in [oracle] + ([out] if out else []):
            observe(file,case == "cached")
            assert OBSOLETE.split("/")[-1][:32].encode() not in file.read_bytes()
        if case == "private":
            moved = d.rename(work/"moved")
            provider = moved/"lib"/P["OLD"]
            observe(moved/out.name,False)
        print(case, "published" if out else "selected SET refused")


if __name__ == "__main__":
    suite, tool = (Path(p).resolve() for p in sys.argv[1:])
    with TemporaryDirectory(prefix="patchelf-shrink-set-") as tmp:
        work = Path(tmp)
        official(work,suite,suite/"src/patchelf",tool)
        png(work,suite/"src/patchelf",tool)
