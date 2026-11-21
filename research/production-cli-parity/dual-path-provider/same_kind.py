"""Compare ordinary and forced SET on two original RPATHs or two RUNPATHs."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile

fixture = runpy.run_path(str(Path(__file__).with_name("replay.py")))


def compare(root, editors, reuse_printed):
    library, soname = fixture["build_package"](root)
    template = library.read_bytes()
    source = root / "original.so"
    for tag in (15, 29):
        original = fixture["install_both"](template, tag, tag)
        source.write_bytes(original)
        library.write_bytes(original)
        assert fixture["lookup"](root) == (22, ["secondPATH/" + soname])
        for force in (False, True):
            for editor in editors:
                text = (subprocess.check_output([editor, "--print-rpath", source], text=True).strip()
                        if reuse_printed else "newpath")
                if reuse_printed:
                    assert text == "secondPATH"
                directory = "firstPATH" if tag == 29 and force else text
                expected = [[tag, "firstPATH"], [15 if force else 29, text]]
                subprocess.run([editor, *(["--force-rpath"] if force else []),
                                "--set-rpath", text, "--output", library, source],
                               check=True, capture_output=True)
                rows = fixture["paths"](library.read_bytes())
                assert rows == expected and source.read_bytes() == original
                printed = subprocess.check_output([editor, "--print-rpath", library], text=True).strip()
                code, bindings = fixture["lookup"](root)
                assert (code, bindings) == ({"firstPATH": 11, "secondPATH": 22, "newpath": 42}[directory],
                                            [directory + "/" + soname])
                provider = root / directory / soname
                provider.rename(root / "withdrawn")
                assert fixture["lookup"](root) == (127, [])
                (root / "withdrawn").rename(provider)
                yield dict(editor=editor.name, originalTag=tag, force=force, rows=rows,
                           printed=printed, bindings=bindings, exit=code, withdrawal=127)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editors", type=Path, nargs="+")
    parser.add_argument("--reuse-printed", action="store_true")
    args = parser.parse_args()
    editors = [p.absolute() for p in args.editors]
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(dict(binaries={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                        for p in editors},
                              cases=list(compare(Path(temp), editors, args.reuse_printed))), indent=2))
