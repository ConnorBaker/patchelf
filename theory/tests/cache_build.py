"""Check BUILD warnings, refusal order and publication against the pinned upstream tool."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BUILD = "--build-resolution-cache"


def invoke(tool, *args):
    return subprocess.run([tool, *args], capture_output=True)


def diagnostic(result):
    return result.stderr.split(b": ", 1)[-1] if result.returncode else result.stderr


def cached_debug(work, upstream, selected):
    provider = work / "libdebugprovider.so"
    client = work / "consumer.so"
    for path, source, flags in [
        (provider, "int provider(void) { return 31; }", []),
        (client, "extern int provider(void); int answer(void) { return provider()+11; }",
         ["-Wl,--spare-dynamic-tags=8", "-Wl,--build-id", "-Wl,-rpath," + str(work),
          "-L" + str(work), "-ldebugprovider"]),
    ]:
        subprocess.run(["cc", "-shared", "-fPIC", "-x", "c", "-", "-o", path, *flags],
                       input=source.encode(), check=True)

    def packet(path):
        return subprocess.check_output(["readelf", "-x", ".note.nixos.ldcache", path])

    def call(path):
        return invoke(sys.executable, "-c", "import ctypes,sys; sys.exit(ctypes.CDLL(sys.argv[1]).answer())", path)

    for builder in (upstream, selected):
        marked, tagged, printed, again = (work / n for n in ("marked", "tagged", "printed", "again"))
        subprocess.run([builder, BUILD, "--output", marked, client], check=True)
        original_packet = packet(marked)
        assert b"Hex dump" in original_packet and b"(DEBUG)" not in subprocess.check_output(["readelf", "-d", marked])
        subprocess.run([selected, "--add-debug-tag", "--output", tagged, marked], check=True)
        stdout = subprocess.check_output([selected, "--print-needed", "--add-debug-tag", "--output", printed, marked])
        assert stdout == b"libdebugprovider.so\n" and printed.read_bytes() == tagged.read_bytes()
        assert packet(tagged) == original_packet and b"(DEBUG)" in subprocess.check_output(["readelf", "-d", tagged])
        assert all(call(path).returncode == 42 for path in (marked, tagged))
        subprocess.run([selected, "--add-debug-tag", "--output", again, tagged], check=True)
        assert again.read_bytes() == tagged.read_bytes()
        subprocess.run([selected, BUILD, "--output", again, tagged], check=True)
        assert again.read_bytes() == tagged.read_bytes()
        away = provider.rename(work / "withdrawn.so")
        try:
            missing = call(tagged)
            assert missing.returncode != 0 and provider.name.encode() in missing.stderr
        finally:
            away.rename(provider)
        assert call(tagged).returncode == 42
        direct = b"=" + bytes(provider) + b"\0\0"
        original = marked.read_bytes()
        assert original.count(direct) == 1
        marked.write_bytes(original.replace(direct, direct[:-1] + b"X"))
        again.write_bytes(b"previous output")
        bad = invoke(selected, "--print-needed", "--add-debug-tag", "--output", again, marked)
        assert bad.returncode == 1 and bad.stdout == stdout and again.read_bytes() == b"previous output"


def replay(work, fixtures, upstream, selected):
    static = work/"static"
    subprocess.run(["cc", "-static", "-nostdlib", "-x", "c", "-", "-o", static],
                   input=b"void _start(void) {}\n", check=True)
    for src, text in [(static, b"no dynamic section"), (fixtures/"main", b"no DT_NEEDED entries or run path")]:
        original = src.read_bytes()
        results = []
        for tool in (upstream, selected):
            dest = work/(tool.name+".out")
            dest.write_bytes(b"previous output")
            result = invoke(tool, BUILD, "--output", dest, src)
            assert result.returncode == 0 and not result.stdout and text in result.stderr, result
            assert dest.read_bytes() == original
            results.append(diagnostic(result))
        assert results[0] == results[1]
        assert src.read_bytes() == original
    dest = work/"protected"
    dest.write_bytes(b"previous output")
    src = fixtures/"main"
    cases = [
        ([BUILD, "--force-rpath"], b"missing filename"),
        (["--print-needed", BUILD, "--force-rpath", "--output", dest, src], b"cannot be combined"),
        ([BUILD, "--set-rpath", "x", "--add-rpath", "y", "--force-rpath", src], b"cannot be combined"),
        ([BUILD, "--set-rpath", "x", "--add-rpath", "y", "--output", dest, src, src], b"single input file"),
        ([BUILD, "--set-rpath", "x", "--add-rpath", "y", "--output", dest, src], b"not allowed"),
    ]
    for args, reason in cases:
        results = [invoke(tool, *args) for tool in (upstream, selected)]
        assert all(r.returncode == 1 and not r.stdout and reason in r.stderr for r in results), results
        assert diagnostic(results[0]) == diagnostic(results[1])
        assert dest.read_bytes() == b"previous output"
    print("both warning files published exact originals; five conflicting invocations preserved stdout and destination")
    cached_debug(work, upstream, selected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--selected", type=Path, default=ROOT/".lake/build/bin/patchelf-theory")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-cache-argv-") as tmp:
        replay(Path(tmp), args.fixtures.resolve(), args.upstream.resolve(), args.selected.resolve())
