"""Compare two orders of one package migration, observing the actual private provider."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

OLD = "libmigration_old.so"
NEW = "libmigration_new.so"
FIRST = "$ORIGIN/../first"
NEXT = "$ORIGIN/../second"
ARGS = {"path": ["--add-rpath", NEXT], "name": ["--replace-needed", OLD, NEW]}
HASHES = {
    "selected": "9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981",
    "upstream": "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261",
}


def sha(file):
    with file.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def provider(file, value):
    subprocess.run(["cc", "-shared", "-fPIC", "-x", "c", "-", "-Wl,-soname," + file.name,
                    "-o", file], input=f"int chosen(void) {{ return {value}; }}", text=True, check=True)


def fixture(root):
    for directory in ["bin", "first", "second"]:
        (root / directory).mkdir(parents=True)
    for folder, name, value in [("first", OLD, 37), ("second", NEW, 59)]:
        provider(root / folder / name, value)
    # Export two inert labels so the original pool already contains both requested
    # spellings as suffixes. Neither label is a DT_NEEDED or a path observation.
    labels = root / "labels.S"
    labels.write_text(".section .rodata\n" + "".join(
        f'.global "reserve-{name}"\n"reserve-{name}": .byte 0\n' for name in [FIRST + ":" + NEXT, NEW])
        + '.section .note.GNU-stack,"",%progbits\n')
    subprocess.run(["cc", "-x", "c", "-", "-x", "none", labels, root / "first" / OLD, "-Wl,--export-dynamic",
                    "-Wl,--enable-new-dtags,-rpath," + FIRST, "-ldl", "-o", root / "bin/app"],
                   input="""#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
extern int chosen(void);
int main(void) {
    Dl_info info;
    if (!dladdr((void *)chosen, &info)) return 2;
    printf("%d %s\\n", chosen(), info.dli_fname);
    return 0;
}
""", text=True, check=True)
    labels.unlink()


def observe(root):
    app = root / "bin/app"
    env = {"PATH": os.defpath, "LC_ALL": "C"}
    table = subprocess.check_output(["readelf", "-dW", app], text=True, env=env)
    rows = re.findall(r"\((NEEDED|RUNPATH|RPATH)\).*?\[(.*?)\]", table)
    guest = subprocess.run([app], text=True, capture_output=True, env=env)
    if guest.returncode == 0:
        number, name = guest.stdout.strip().split(" ", 1)
        provider = [int(number), str(Path(name).resolve().relative_to(root))]
    else:
        assert guest.returncode == 127 and "cannot open shared object file" in guest.stderr, guest
        provider = None
    return {"needed": [v for k, v in rows if k == "NEEDED"],
            "paths": [[k, v] for k, v in rows if k != "NEEDED"], "provider": provider}


def main(selected, upstream, work):
    original = work / "original"
    fixture(original)
    initial = observe(original)
    assert initial["paths"] == [["RUNPATH", FIRST]] and initial["needed"].count(OLD) == 1
    assert initial["provider"] == [37, "first/" + OLD]
    wanted_names = [NEW if name == OLD else name for name in initial["needed"]]
    wanted_path = [["RUNPATH", FIRST + ":" + NEXT]]
    results = {}
    for label, binary in [("selected", selected), ("upstream", upstream)]:
        assert sha(binary) == HASHES[label]
        results[label] = {}
        for steps in [("path", "name"), ("name", "path"), ("path+name",)]:
            root = work / "installed"
            shutil.copytree(original, root)
            states = []
            applied = set()
            for step in steps:
                args = [arg for op in step.split("+") for arg in ARGS[op]]
                cmd = subprocess.run([binary, *args, root / "bin/app"], capture_output=True, text=True)
                states.append({"edit": step, "status": cmd.returncode, "stderr": cmd.stderr.replace(str(root), "<pkg>"),
                               "observed": observe(root)})
                cmd.check_returncode()
                applied.update(step.split("+"))
                observed = states[-1]["observed"]
                assert observed["needed"] == (wanted_names if "name" in applied else initial["needed"])
                assert observed["paths"] == (wanted_path if "path" in applied else initial["paths"])
                expected = [59, "second/" + NEW] if len(applied) == 2 else (
                    None if "name" in applied else initial["provider"])
                assert observed["provider"] == expected
            moved = root.rename(work / "moved")
            result = {"steps": states, "relocated": observe(moved)}
            assert result["relocated"] == states[-1]["observed"]
            provider(moved / "first" / NEW, 83)
            shadow = observe(moved)
            assert shadow == {**result["relocated"], "provider": [83, "first/" + NEW]}
            result["earlier_same_name"] = shadow["provider"]
            (moved / "first" / NEW).unlink()
            (moved / "second" / NEW).unlink()
            result["after_withdrawal"] = observe(moved)["provider"]
            assert result["after_withdrawal"] is None
            shutil.rmtree(moved)
            results[label][" ".join(steps)] = result
    return {"binary_sha256": HASHES, "original": initial, "results": results}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selected", type=Path, help="Lean executable or its .zst archive")
    parser.add_argument("upstream", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-package-meaning-") as temp:
        work = Path(temp)
        selected = args.selected.resolve()
        if selected.suffix == ".zst":
            with (work / "patchelf").open("wb") as target:
                subprocess.run(["zstd", "-qdc", selected], stdout=target, check=True)
            selected = work / "patchelf"
            selected.chmod(0o700)
        print(json.dumps(main(selected, args.upstream.resolve(), work), indent=2))
