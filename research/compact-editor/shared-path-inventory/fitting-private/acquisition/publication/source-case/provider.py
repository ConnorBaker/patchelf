"""Change the elected dependency and request while retaining the original ELF layout."""
import shutil
import subprocess


def exercise(fixture, package, tool, probe):
    root = package.parent
    old = root / "original-long-provider"
    new = root / "four"
    new.mkdir()
    for directory, value in [(old, 31), (new, 47)]:
        subprocess.run(["cc", "-shared", "-nostdlib", "-fPIC", "-Wl,--build-id=none,-soname,libkit.so",
                        "-x", "c", "-", "-o", directory / "libkit.so"], check=True,
                       input=f"int answer(void) {{ return {value}; }}".encode())
    src = package.read_bytes()
    assert src.count(b"libfit.so\0") == 1
    changed = root / "other-dependency.so"
    changed.write_bytes(src.replace(b"libfit.so\0", b"libkit.so\0"))
    request = "$ORIGIN/four"
    predicted = root / "constructor-output.so"
    assert probe(changed, request, predicted) == "qualified"

    def output(*args):
        return subprocess.check_output([tool, *args])

    assert fixture.guest(changed) == (31, 36)
    assert output("--print-needed", changed) == b"libkit.so\n"
    for printing in (False, True):
        actual = root / f"qualified-{printing}.so"
        shutil.copyfile(changed, actual)
        flags = ["--print-rpath"] if printing else []
        assert output(*flags, "--set-rpath", request, actual) == (b"$ORIGIN/original-long-provider\n" if printing else b"")
        assert actual.read_bytes() == predicted.read_bytes()
        assert (output("--print-rpath", actual), output("--print-needed", actual)) == (b"$ORIGIN/four\n", b"libkit.so\n")
        assert fixture.guest(actual) == (47, 36)
    (new / "libkit.so").unlink()
    assert fixture.guest(actual) is None
    print("Changed dependency libkit.so and literal $ORIGIN/four qualified; original 31/36, both edits 47/36, withdrawal failed to load")
