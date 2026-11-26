"""Check BUILD warnings, refusal order and publication against the pinned upstream tool."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BUILD = "--build-resolution-cache"


def invoke(tool, *args):
    return subprocess.run([tool, *args], capture_output=True)


def diagnostic(result):
    return result.stderr.split(b": ", 1)[-1] if result.returncode else result.stderr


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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("--selected", type=Path, default=ROOT/".lake/build/bin/patchelf-theory")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-cache-argv-") as tmp:
        replay(Path(tmp), args.fixtures.resolve(), args.upstream.resolve(), args.selected.resolve())
