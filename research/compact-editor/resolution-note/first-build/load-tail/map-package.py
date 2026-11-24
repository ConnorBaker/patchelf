"""Check first-cache publication and streamed renaming on an installed provider."""

import hashlib
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path.cwd()
sys.path.insert(0, str(root / "editor/tests"))
from comparison import sections
from interpreter import address_of_object

named = runpy.run_path(
    str(root / "research/compact-editor/resolution-note/section-owners/replay.py")
)["named"]
z = Path("/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib")


def run(*args, **kw):
    return subprocess.run(args, capture_output=True, check=True, **kw)


with tempfile.TemporaryDirectory() as tmp:
    p = Path(tmp)
    lib = p / "linked.so"
    src = p / "original.so"
    out = p / "out.so"
    viewer = p / "read"
    run(
        "cc",
        "-fuse-ld=bfd",
        "-nostdlib",
        "-fPIC",
        "-shared",
        "-Wl,--hash-style=both,-rpath," + str(z),
        "-xc",
        "-",
        "-x",
        "none",
        z / "libz.so.1",
        "-o",
        lib,
        input=b"extern const char *zlibVersion(void); const char *package_version(void){ return zlibVersion(); } int package_status(void){ return zlibVersion()[0]; } char declared_byte=42;",
    )
    run(
        "cc",
        root / "research/compact-editor/resolution-note/section-owners/observe.c",
        "-ldl",
        "-o",
        viewer,
    )
    probe = p / "lookup"
    run(
        "cc",
        "-xc",
        "-",
        "-ldl",
        "-o",
        probe,
        input=b"#include <dlfcn.h>\n#include <stdio.h>\nint main(int n,char **v){void *h=dlopen(v[1],RTLD_NOW); if(!h)return 2; if(n>3){unsigned char *b=dlsym(h,v[2]); if(!b)return 3; return putchar(*b)==EOF;} const char *(*f)(void)=dlsym(h,v[2]); if(!f)return 3; fputs(f(),stdout);return 0;}",
    )
    desc = b"libz.so.1\0=" + bytes(z / "libz.so.1") + b"\0\0"
    for offset in (56, 60):
        src.write_bytes(
            address_of_object(lib.read_bytes(), b"declared_byte", offset, sections)
        )
        original = run(probe, src, "declared_byte", "byte").stdout[0]
        assert run(probe, src, "package_version").stdout == b"1.3.2"
        for name, tool in zip(
            ("upstream", "previous", "joined"), sys.argv[1:], strict=True
        ):
            tool = Path(tool).resolve()
            for keep in ([], ["--no-clobber-old-sections"]):
                effects = []
                for prints in ([], ["--print-rpath"]):
                    out.write_bytes(b"untouched")
                    with subprocess.Popen(
                        [
                            tool,
                            *keep,
                            *prints,
                            "--build-resolution-cache",
                            "--rename-dynamic-symbols",
                            "/dev/stdin",
                            "--output",
                            out,
                            src,
                        ],
                        stdin=subprocess.PIPE,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                    ) as proc:
                        proc.stdin.write(b"package_version ackage_version\n\n")
                        proc.stdin.flush()
                        if name == "previous":
                            proc.stdin.close()
                        ret = proc.wait(timeout=5)
                        error = proc.stderr.read().decode().strip()
                        assert proc.stdout.read() == (
                            bytes(z) + b"\n" if prints else b""
                        )
                    output = out.read_bytes()
                    if ret:
                        assert output == b"untouched"
                        effects.append((ret, error))
                        continue
                    seen = run(probe, out, "declared_byte", "byte").stdout[0]
                    actual = run(viewer, out).stdout.decode()
                    assert any(
                        desc.hex() in l.split()[-1]
                        for l in actual.splitlines()
                        if l.startswith("segment 4 ")
                    )
                    assert any(
                        desc in output[r[4] : r[4] + r[5]]
                        for n, r in named(output)
                        if n == b".note.nixos.ldcache"
                    )
                    assert (
                        actual.endswith("package 49\n")
                        and run(probe, out, "ackage_version").stdout == b"1.3.2"
                    )
                    assert (
                        subprocess.run(
                            [probe, out, "package_version"], capture_output=True
                        ).returncode
                        != 0
                    )
                    effects.append((ret, seen, hashlib.sha256(output).hexdigest()))
                assert effects[0] == effects[1]
                status = effects[0][0]
                if name == "upstream":
                    assert status == 0 and effects[0][1] != original
                elif name == "previous" or offset == 60:
                    assert status == 1
                else:
                    assert status == 0 and effects[0][1] == original
                print(name, offset, original, keep, effects[0], flush=True)
