"""Follow the exported byte and the added dependency with libdl in a fresh process."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
fixture = runpy.run_path(str(HERE.parent / "tail-only.py"))
REQUEST = fixture["REQUEST"]
UPSTREAM = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
PROBE = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!h) return 2;
    unsigned char *obj = dlsym(h, "_start");
    unsigned char *sampled = dlsym(h, "sampled");
    int *provider = dlsym(h, "package_observation");
    Dl_info info;
    if (!obj || !sampled) return 3;
    printf("%u %u\n", *obj, *sampled);
    if (provider) {
        if (!dladdr(provider, &info)) return 4;
        printf("%d %s\n", *provider, info.dli_fname);
    }
    return 0;
}
"""


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def use(work, archives, upstream):
    editors = {"upstream": upstream}
    for label, expected in fixture["NATIVE"].items():
        editor = work / label
        with editor.open("wb") as out:
            subprocess.run(["zstd", "-qdc", archives / expected / "patchelf.zst"], stdout=out, check=True)
        assert sha(editor) == expected
        editor.chmod(0o700)
        editors[label] = editor
    for name in ["grow.py", "probe.s", "dynamic.ld"]:
        data = subprocess.check_output(["git","-C",HERE,"show",fixture["TEMPLATE"]+":lean/tests/fixtures/page-tail/"+name])
        (work / name).write_bytes(data)
    original, _ = runpy.run_path(str(work / "grow.py"))["build"](work, "/original/long", "libsample.so")
    assert hashlib.sha256(original).hexdigest() == "0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    original = bytearray(original)
    original[268] = 17
    struct.pack_into("<HQQ", original, 270, 8, 0x400198 + 160, 1)
    original[0x198 + 160] = 0x85
    for name in ["bin", "lib"]:
        (work / name).mkdir()
    src = work / "bin" / "original"
    src.write_bytes(original)
    src.chmod(0o755)
    assert sha(src) == "dab19b83b36701c4605921f87c690b83a5f156a7732c39f99f3d8b58046b8a1f"
    probe = work / "probe"
    subprocess.run(["cc","-x","c","-","-ldl","-o",probe],input=PROBE,text=True,check=True)
    lib = work / "lib" / "long-directory-name"
    subprocess.run(["cc","-shared","-nostdlib","-fPIC","-Wl,--build-id=none","-x","c","-","-o",lib],
                   input="int package_observation = 917;",text=True,check=True)

    def observe(file):
        rows = subprocess.check_output([probe,file],text=True).splitlines()
        byte, sampled = map(int, rows[0].split())
        result = dict(byte=byte, sampled=sampled, startup=subprocess.run([file]).returncode, sha=sha(file))
        if len(rows) > 1:
            value, owner = rows[1].split(" ", 1)
            assert Path(owner).samefile(lib)
            result.update(provider=int(value), providerFile=lib.name)
        return result

    records = {"original": observe(src)}
    for name, editor in editors.items():
        out = work / "bin" / (name+"-out")
        for option in ["--set-rpath", "--set-soname", "--add-needed"]:
            out.unlink(missing_ok=True)
            run = subprocess.run([editor,option,REQUEST,"--output",out,src],capture_output=True,text=True)
            row = {"status":run.returncode}
            if run.returncode == 0:
                # A fresh file's mode depends on umask and editor. Test execution on an executable file.
                out.chmod(0o755)
                row.update(observe(out))
                dyn = subprocess.check_output(["readelf","-Wd",out],text=True)
                tag = {"--set-rpath":"RUNPATH","--set-soname":"SONAME","--add-needed":"NEEDED"}[option]
                assert any("("+tag+")" in line and "["+REQUEST+"]" in line for line in dyn.splitlines())
                if option == "--add-needed":
                    assert row["provider"] == 917
            else:
                assert not out.exists()
                row["error"] = run.stderr.strip()
            assert src.read_bytes() == original
            records[name + " " + option] = row
    assert records["original"]["startup"] == 53 and records["original"]["byte"] == 133
    assert records["candidate --set-rpath"]["byte"] == 133 and records["candidate --set-rpath"]["startup"] == 53
    for n in ["selected", "candidate"]:
        r = records[n+" --add-needed"]
        assert (r["byte"],r["sampled"],r["startup"],r["provider"]) == (0,0,0,917)
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives",type=Path)
    parser.add_argument("upstream",type=Path)
    a = parser.parse_args()
    assert sha(a.upstream) == UPSTREAM
    with tempfile.TemporaryDirectory(prefix="patchelf-declaration-") as tmp:
        records = use(Path(tmp), a.archives, a.upstream.resolve())
        print(json.dumps({"native":fixture["NATIVE"],"upstream":UPSTREAM,"operand":REQUEST,"results":records},indent=2))
