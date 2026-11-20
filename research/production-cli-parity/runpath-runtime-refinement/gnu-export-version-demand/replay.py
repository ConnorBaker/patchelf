"""Build the versioned i386 DSO and run each public edit and real lookup."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

from split import split


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def variant(src, out, changes):
    contents = bytearray(src.read_bytes())
    for offset, value in changes.items():
        struct.pack_into("<I", contents, offset, value)
    out.write_bytes(contents)


def main():
    p = argparse.ArgumentParser(__doc__)
    for name in ("prefix", "qemu", "old", "candidate", "out"):
        p.add_argument("--" + name, required=True, type=Path)
    p.add_argument("--additional", type=Path)
    a = p.parse_args()
    dest = a.out.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    pkg = Path(__file__).resolve().parent
    sysroot = a.prefix / "i686-linux-gnu"
    lib = sysroot / "lib"
    env = dict(os.environ, LD_LIBRARY_PATH=str(a.prefix / "lib/aarch64-linux-gnu"))
    phases = []
    def build(tool, *args):
        subprocess.run([a.prefix / "bin" / ("i686-linux-gnu-" + tool), *args],
                       cwd=dest, env=env, check=True, timeout=30)
    for name in ("dep.s", "provider.s", "vers", "driver.c"):
        shutil.copyfile(pkg / "fixture" / name, dest / name)
    for name in ("dep", "provider"):
        build("as", "--32", name + ".s", "-o", name + ".o")
    build("ld", "-shared", "-soname", "old.so", "-o", "old.so", "dep.o")
    shutil.copyfile(dest / "old.so", dest / "V2")
    build("ld", "-shared", "--hash-style=both", "-soname", "new.so",
          "--version-script=vers", "--no-as-needed", "-o", "provider.so",
          "provider.o", "-L.", "-l:old.so")
    build("gcc", "-B" + str(a.prefix / "bin") + "/", "-fno-pie", "-fno-stack-protector",
          "-c", "driver.c", "-o", "driver.o")
    build("ld", "-o", "driver", "-dynamic-linker", "/lib/ld-linux.so.2",
          lib / "crt1.o", lib / "crti.o", "driver.o", lib / "libc.so.6",
          lib / "libc_nonshared.a", lib / "ld-linux.so.2", lib / "crtn.o")
    def file(name):
        return dest / (name + ".so")
    for name, count, mode in [("alias2", 2, "alias"), ("safe2", 2, "safe"),
                              ("alias4", 4, "alias")]:
        subprocess.run([sys.executable, pkg / "mutate.py", file("provider"),
                        file(name), str(count), mode], check=True, stdout=subprocess.DEVNULL)
    assert sha(file("alias2")) == "7e50371762f5df661f69559bf1608f2e862bf06563a083ad0ab07e5791eb5426"
    variant(file("alias2"), file("sysv-only"), {0x2f90: 24})
    variant(file("sysv-only"), file("sysv-empty"), {0xfc: 0, 0x100: 0, 0x104: 0})
    variant(file("sysv-only"), file("sysv-converge"), {0x118: 3})
    variant(file("sysv-only"), file("sysv-cycle"), {0xfc: 1, 0x10c: 1})
    variant(file("alias2"), file("gnu-zero-bloom"), {0x12c: 0, 0x134: 0xffffffff})
    variant(file("alias2"), file("gnu-only"), {0x2f88: 24})
    assert struct.unpack_from("<I", file("alias2").read_bytes(), 0x2f88)[0] == 4
    for name in ("alias2", "sysv-only"):
        for spare in (True, False):
            file(name + ("-copy" if spare else "-no-copy")).write_bytes(split(file(name), spare))

    def lookup(path):
        calls = []
        for ver in ("V1", "V2"):
            result = subprocess.run([a.qemu, "-L", sysroot, "-E", "LD_LIBRARY_PATH=" + str(dest),
                                 dest / "driver", path, "answer", ver],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=6)
            calls.append(result.returncode)
        return calls
    binaries = {"old": a.old, "candidate": a.candidate}
    if a.additional:
        binaries["additional"] = a.additional
    cases = ["alias2", "safe2", "alias4", "gnu-only", "sysv-only", "sysv-empty",
             "sysv-converge", "sysv-cycle", "gnu-zero-bloom", "alias2-copy",
             "alias2-no-copy", "sysv-only-copy", "sysv-only-no-copy"]
    for case in cases:
        src = file(case)
        before_hash = sha(src)
        expected = [92, 92] if case in ("gnu-zero-bloom", "sysv-empty") else [35, 92]
        assert lookup(src) == expected, case
        for label, binary in binaries.items():
            output = file(case + "-" + label)
            output.write_bytes(b"sentinel")
            run = subprocess.run([binary, "--replace-needed", "old.so", "V2", "--output",
                                  output, src], stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True, timeout=8)
            row = dict(case=case, binary=label, source=before_hash, source_returns=expected,
                       rc=run.returncode, diagnostic=run.stdout.strip(), output=sha(output))
            if run.returncode:
                assert output.read_bytes() == b"sentinel"
                if label != "old":
                    assert case == "sysv-cycle", row
            else:
                row["returns"] = lookup(output)
                if label != "old":
                    assert case != "sysv-cycle" and row["returns"] == expected, row
                elif case in ("alias2", "gnu-only", "sysv-only", "sysv-converge"):
                    assert row["returns"] == [92, 35], row
                if "-copy" in case and label != "old":
                    data = output.read_bytes()
                    row["needed_index"] = struct.unpack_from("<I", data, 0x2ff4)[0]
                    row["nominal_versym"] = struct.unpack_from("<I", data, 0x303c)[0]
                    row["live_versym"] = struct.unpack_from("<I", data, 0x503c)[0]
                    if case.endswith("-no-copy"):
                        assert (row["needed_index"], row["live_versym"]) == (14, 0x2fee)
                    else:
                        assert (row["needed_index"], row["nominal_versym"], row["live_versym"]) == (31, 0x2fee, 0x1be)
                        intervention = file(case + "-" + label + "-intervention")
                        variant(output, intervention, {0x503c: 0x2fee})
                        row["intervention_returns"] = lookup(intervention)
                        assert row["intervention_returns"] == [92, 35], row
            assert before_hash == sha(src)
            phases.append(row)
    result = dict(binary_sha256={k: sha(v) for k, v in binaries.items()}, cases=phases)
    (dest / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(len(phases), "public edits;", dest / "results.json")


if __name__ == "__main__":
    main()
