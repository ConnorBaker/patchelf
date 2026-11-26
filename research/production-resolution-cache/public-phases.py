"""Check public BUILD after both a path edit and a dependency substitution."""
import argparse
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


def run(*args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, **kwargs)


def guest(file):
    return subprocess.run([file], cwd="/", env={}, capture_output=True).returncode


def compare(work, fixtures, editors, setup):
    old = work/"old"
    new = work/"new"
    for folder, soname in [(old, "libfoo.so"), (new, "libFOO.so")]:
        folder.mkdir()
        shutil.copy2(fixtures/"libbar.so", folder/"libbar.so")
        shutil.copy2(fixtures/"libfoo.so", folder/soname)
        run(editors[0], "--set-rpath", "$ORIGIN", folder/soname)
    source = work/"original"
    shutil.copy2(fixtures/"main", source)
    run(setup, "--set-rpath", old, source)
    headers = run("readelf", "-lW", source, text=True).stdout
    print(setup.name, "original PT_NOTE count", sum(row.lstrip().startswith("NOTE ") for row in headers.splitlines()), flush=True)
    original = source.read_bytes()
    assert guest(source) == 46
    expected = b"libFOO.so\0=" + bytes(new/"libFOO.so") + b"\0\0"
    packets = []
    for i, editor in enumerate(editors):
        bare = work/f"bare-{i}"
        printed = work/f"printed-{i}"
        edits = ["--replace-needed", "libfoo.so", "libFOO.so", "--set-rpath", new, "--build-resolution-cache"]
        printed_result = run(editor, "--print-rpath", "--print-needed", *edits, "--output", printed, source)
        bare_result = run(editor, *edits, "--output", bare, source)
        assert not bare_result.stdout and not bare_result.stderr and not printed_result.stderr
        assert printed_result.stdout == bytes(old) + b"\nlibfoo.so\nlibc.so.6\n", printed_result.stdout
        assert bare.read_bytes() == printed.read_bytes() and source.read_bytes() == original
        assert run(editor,"--print-rpath","--print-needed",bare).stdout == bytes(new) + b"\nlibFOO.so\nlibc.so.6\n"
        packet = work/f"packet-{i}"
        run("objcopy","--dump-section",f".note.nixos.ldcache={packet}",bare,work/f"copy-{i}")
        raw = packet.read_bytes()
        assert expected in raw and b"libfoo.so\0" not in raw, (expected,raw)
        packets.append(raw)
        bare.chmod(0o755)
        assert guest(bare) == 46
        after = bare.read_bytes()
        repeat = run(editor, "--build-resolution-cache", bare)
        assert not repeat.stdout and bare.read_bytes() == after
        hidden = work/"withdrawn"
        new.rename(hidden)
        try:
            assert guest(bare) == 127
            stale_dest = work/f"sentinel-{i}"
            stale_dest.write_bytes(b"previous output")
            # A missing absolute directory changes an exact resolution into a deferred hint.
            stale = subprocess.run([editor, "--build-resolution-cache", "--output", stale_dest, bare],capture_output=True)
            assert stale.returncode and b"already present" in stale.stderr and stale_dest.read_bytes() == b"previous output"
        finally:
            hidden.rename(new)
        assert guest(bare) == 46
        print(editor.name, "original print, final descriptor, exact repeat, stale refusal, clean guest 46/127/46")
    assert all(packet == packets[0] for packet in packets)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path)
    parser.add_argument("editors", type=Path, nargs="+", help="pinned upstream first, then candidate(s)")
    args = parser.parse_args()
    editors = [editor.resolve() for editor in args.editors]
    for setup in dict.fromkeys((editors[0], editors[-1])):
        with TemporaryDirectory(prefix="elf-build-phases-") as tmp:
            compare(Path(tmp), args.fixtures.resolve(), editors, setup)
