"""Compare both public shrink commands and the native DSO consumer on Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("lean_binary", type=Path)
parser.add_argument("upstream_binary", type=Path)
parser.add_argument("--fixed", action="store_true",
                    help="expect byte-name dependency preservation after production adbb3b3")
args = parser.parse_args()
tools = {"lean": args.lean_binary.resolve(), "upstream": args.upstream_binary.resolve()}
digest = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix="patchelf-shrink-") as work:
    root = Path(work)
    def run(argv, *, check=True):
        return subprocess.run(argv, cwd=root, check=check, capture_output=True,
                              env={"PATH": os.defpath, "LC_ALL": "C"})
    def path_text(file):
        lines = run(["readelf", "-dW", file]).stdout.splitlines()
        return [line.split(b"[", 1)[1].rstrip(b"]").decode() for line in lines if b"(RUNPATH)" in line]
    (root/"p.c").write_text("int shade(void) { return 17; }\n")
    (root/"c.c").write_text("extern int shade(void); int query(void) { return shade(); }\n")
    (root/"loader.c").write_text("""
#include <dlfcn.h>
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    void *dso = dlopen(argv[1], RTLD_NOW);
    if (!dso) return 3;
    int (*query)(void) = (int (*)(void))dlsym(dso, "query");
    return !query || query() != 17;
}
""")
    run(["cc", "loader.c", "-o", "loader", "-ldl"])
    for directory in ["a", "b"]:
        (root/directory).mkdir()
    a, b = "/proc/self/cwd/a", "/proc/self/cwd/b"
    record = {"binary_sha256": {k: digest(v) for k, v in tools.items()}, "cases": {}}
    for case, name, dirs, prefixes in [
        ("ordinary", b"libshade_a.so", [a,b], []),
        ("absent-prefix", b"libshade_b.so", [a,b], ["/absent"]),
        ("relative", b"libshade_c.so", ["$ORIGIN/b",a,b], ["/absent"]),
        ("byte-name", b"libshade_\xff.so", [a,b], []),
    ]:
        provider = b"b/" + name
        run([b"cc", b"-fPIC", b"-shared", b"-nostdlib", b"p.c", b"-Wl,-soname,"+name,
             b"-o", provider])
        source = case + ".so"
        run([b"cc", b"-fPIC", b"-shared", b"-nostdlib", b"c.c", b"-Lb", b"-l:"+name,
             b"-Wl,--enable-new-dtags,-rpath," + ":".join(dirs).encode(), b"-o", source.encode()])
        assert run(["./loader", "./"+source]).returncode == 0
        original = digest(root/source)
        row = {"name_hex": name.hex(), "original_path": dirs, "source_sha256": original,
               "provider_sha256": digest(root/os.fsdecode(provider)), "prefixes": prefixes}
        for label, binary in tools.items():
            row[label] = {}
            for mode in ["--shrink-rpath", "--remove-rpath"]:
                output = case + label + mode + ".so"
                extra = ["--allowed-rpath-prefixes", ":".join(prefixes)] if prefixes and mode == "--shrink-rpath" else []
                run([binary, mode, *extra, "--output", output, source])
                rows = path_text(output)
                loaded = run(["./loader", "./"+output], check=False).returncode
                if mode == "--remove-rpath":
                    assert rows == [] and loaded == 3, (case,label,rows,loaded)
                else:
                    expect = "" if case == "absent-prefix" or case == "byte-name" and label == "lean" and not args.fixed else "$ORIGIN/b" if case == "relative" else b
                    assert rows == [expect] and loaded == (0 if expect else 3), (case,label,rows,loaded)
                row[label][mode] = {"RUNPATH": rows, "dlopen_client_status": loaded,
                                    "output_sha256": digest(root/output)}
                assert digest(root/source) == original
        record["cases"][case] = row
    # Upstream checks ambient errno when diagnosing an invalid ELF. A preceding
    # missing probe can therefore swallow an unrelated format error on Linux.
    provider = root/"b"/"libmalformed.so"
    run(["cc", "-shared", "-fPIC", "-nostdlib", "p.c", "-Wl,-soname,libmalformed.so",
         "-o", provider])
    for label,dirs in [("short-first", [b,a]), ("absent-first", [a,b])]:
        run(["cc", "-shared", "-fPIC", "-nostdlib", "c.c", "-Lb", "-l:libmalformed.so",
             "-Wl,-rpath,"+":".join(dirs), "-o", label+".so"])
    provider.write_bytes(provider.read_bytes()[:51])
    record["malformed_order"] = {}
    for case in ["short-first", "absent-first"]:
        source = root/(case+".so")
        record["malformed_order"][case] = {"source_sha256": digest(source)}
        for label,binary in tools.items():
            output = root/(case+label+".so")
            attempt = run([binary,"--shrink-rpath","--output",output,source], check=False)
            success = case == "absent-first" and label == "upstream"
            assert (attempt.returncode == 0) == output.exists() == success, (case,label,attempt.stderr)
            assert record["malformed_order"][case]["source_sha256"] == digest(source)
            record["malformed_order"][case][label] = dict(status=attempt.returncode, published=output.exists(),
                path=path_text(output) if success else None, diagnostic=attempt.stderr.decode().strip())
    print(json.dumps(record, indent=2))
