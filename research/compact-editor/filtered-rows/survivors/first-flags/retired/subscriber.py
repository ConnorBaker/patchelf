"""Build a GNU DSO whose exported byte aliases one lane of the first NEEDED index."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


stage, cpp, joined, candidate = [Path(arg).resolve() for arg in sys.argv[1:]]
os.chdir(stage / "build")
env = dict(os.environ, LC_ALL="C")
for name in ("LD_PRELOAD", "LD_AUDIT", "LD_LIBRARY_PATH", "PATCHELF_DEBUG"):
    env.pop(name, None)
cc = os.environ.get("CC", "cc")
stamp = 1111111111000000000
lib = stage / "relocated/lib"
binary = stage / "relocated/bin/declared.so"
dest = binary.with_name("declared-result.so")


def run(args, check=True):
    cmd = subprocess.run(args, env=env, text=True, capture_output=True, check=check)
    return dict(rc=cmd.returncode, stdout=cmd.stdout, stderr=cmd.stderr)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


Path("indicator.c").write_text("unsigned char package_needed_index = 1;\n")
Path("read-indicator.c").write_text(
    r"""#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 2) return 1;
    void *h = dlopen(argv[1], RTLD_LOCAL | RTLD_NOW);
    if (!h) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    const unsigned char *index = dlsym(h, "package_needed_index");
    int (*result)(void) = dlsym(h, "result");
    if (!index || !result) return 3;
    printf("%u %d\n", (unsigned)*index, result());
}
"""
)
run([cc, "read-indicator.c", "-ldl", "-o", "read-indicator"])
zlib = Path(run([cc, "-print-file-name=libz.so.1"])["stdout"].strip()).resolve()
shutil.copy2(zlib, lib / "libz.so.1")
tools = {"cpp": cpp, "joined": joined, "candidate": candidate}
cases = {}
for lane in (8, 9):
    script = (
        "SECTIONS { .dynamic : { package_needed_index = . + "
        f"{lane}; *(.dynamic) }}"
        " } INSERT BEFORE .got;\n"
    )
    Path("indicator.ld").write_text(script)
    run(
        [
            cc,
            "-fuse-ld=bfd",
            "-shared",
            "-fPIC",
            "-nostdlib",
            "engine.c",
            "indicator.c",
            "-Wl,--no-as-needed",
            "-Wl,-rpath,$ORIGIN/../lib",
            "-Wl,-T,indicator.ld",
            "-Llib",
            "-l:libdiscard.so.1",
            "-l:libanswer.so.1",
            "-lz",
            "-o",
            binary,
        ]
    )
    initial = digest(binary)
    os.utime(binary, ns=(stamp, stamp))
    before = run(["./read-indicator", binary])["stdout"]
    case = {
        "source": initial,
        "loaded_before": before,
        "linker_script": script,
        "public_symbol": [
            l.strip()
            for l in run(["readelf", "--dyn-syms", "--wide", binary])[
                "stdout"
            ].splitlines()
            if l.endswith("package_needed_index")
        ],
        "runs": {},
    }
    for name, tool in tools.items():
        dest.write_bytes(b"sentinel")
        dest.chmod(0o640)
        os.utime(dest, ns=(stamp, stamp))
        argv = [
            "--no-clobber-old-sections",
            "--print-needed",
            "--remove-needed",
            "libdiscard.so.1",
            "--no-default-lib",
            "--output",
            dest,
            binary,
        ]
        edit = run([tool, *argv], False)
        assert digest(binary) == initial and binary.stat().st_mtime_ns == stamp
        assert edit["stdout"] == "libdiscard.so.1\nlibanswer.so.1\nlibz.so.1\n"
        expected = name == "cpp" or (name == "candidate" and lane == 9)
        assert (edit["rc"] == 0) == expected
        loaded = run(["./read-indicator", dest if expected else binary])["stdout"]
        value, result = map(int, loaded.split())
        assert result == 74
        if expected:
            assert dest.stat().st_mtime_ns != stamp
            assert (value != int(before.split()[0])) == (lane == 8)
            assert (
                run([tool, "--print-needed", dest])["stdout"]
                == "libanswer.so.1\nlibz.so.1\n"
            )
        else:
            assert (
                dest.read_bytes() == b"sentinel"
                and dest.stat().st_mtime_ns == stamp
                and loaded == before
            )
            diagnostic = (
                "changed initialized DYNAMIC object"
                if lane == 8
                else "unsupported changed operation"
            )
            assert diagnostic in edit["stderr"]
        case["runs"][name] = dict(
            process=edit,
            loaded=loaded,
            output_sha256=digest(dest),
            output_mode=oct(dest.stat().st_mode & 0o7777),
            mtime_changed=dest.stat().st_mtime_ns != stamp,
        )
    cases[str(lane)] = case
(lib / "libz.so.1").unlink()
print(
    json.dumps(
        dict(tools={k: digest(t) for k, t in tools.items()}, cases=cases), indent=2
    )
)
