"""Exercise cache construction on authenticated Ubuntu amd64 zlib through an x86-64 loader."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

DISTRO = "f61677c7bdb7c2aa2a243ea781bfd16afcb361cede7b4ef76127a9d8eb9a5242"
DEB = "376249c8de139568221dbb242318cc8cb8f02299e3a62b7432948e1754fbddf9"
PREPARED = "b0a94de860d8189289c28aeabe085e578cc8df7fd50a4b5291cbbdfd8e35a256"
DEFAULT_DIRECTORY = "/lib/x86_64-linux-gnu"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(argv):
    p = subprocess.run(argv, text=True, capture_output=True)
    return dict(status=p.returncode, stdout=p.stdout, stderr=p.stderr)


def check(args, work):
    editor, qemu, root = args.editor.resolve(), args.qemu.resolve(), args.sysroot.resolve()
    package = args.package.resolve()
    if digest(package) == DEB:
        subprocess.run(["dpkg-deb", "-x", package, work / "deb"], check=True)
        original = work / "deb/usr/lib/x86_64-linux-gnu/libz.so.1.3"
    else:
        original = package
    if digest(original) != DISTRO:
        raise ValueError("supply the documented Ubuntu zlib1g .deb or its untouched libz.so.1.3")
    runtime = [qemu, "-L", root]
    machine = struct.unpack_from("<H", editor.read_bytes(), 18)[0]
    editor_cmd = ([*args.editor_prefix] if args.editor_prefix else runtime if machine == 62 else []) + [editor]
    observer = args.observer
    if observer is None:
        observer = work / "observe"
        subprocess.run([args.cc, *args.cc_arg, "-O2", Path(__file__).with_name("observe.c"),
                        "-ldl", "-o", observer], check=True)
    def observe(path):
        proc = run([*runtime, observer.resolve(), path, "zlibVersion"])
        if proc["status"] or f"provider 1.3 {path.resolve()}" not in proc["stdout"].splitlines():
            raise ValueError(f"guest did not call zlibVersion from {path}: {proc}")
        return proc["stdout"].splitlines()

    original_lines = observe(original)
    retained = [line for line in original_lines if line.startswith("runtime ")]
    prop = "5 474e5500 020000c0040000000300000000000000"
    build_id = "3 474e5500 2f47d490170763b8b8e0064675d234bfede6c1db"
    if set(retained) != {"runtime NOTE 8 "+prop, "runtime PROPERTY 8 "+prop, "runtime NOTE 4 "+build_id}:
        raise ValueError(f"unexpected original GNU property or build ID: {retained}")
    directory = args.directory
    expected = (b"libc.so.6\0=" + (directory.rstrip("/")+"/libc.so.6").encode() + b"\0\0").hex()
    cache = "runtime NOTE 4 1671982262 4e69784f5300 " + expected
    record = {"editor": digest(editor), "original": DISTRO, "directory": directory,
              "observer": digest(observer), "qemu": digest(qemu), "original_reads": original_lines,
              "cases": {}, "violations": []}
    for libpath in ("lib/x86_64-linux-gnu/libc.so.6", "usr/lib/x86_64-linux-gnu/libc.so.6"):
        if (root/libpath).is_file():
            record["guest_libc"] = digest(root/libpath)
            break

    def edit(name, src, argv, want_cache=False):
        dest = work / (name+".so")
        cmd = run([*editor_cmd, *argv, "--output", dest, src])
        row = {"source": digest(src), "args": argv, "command": cmd, "published": dest.exists()}
        record["cases"][name] = row
        if cmd["status"]:
            if dest.exists() or name in args.require:
                record["violations"].append(name+": refused or unexpectedly published")
            return None
        if not dest.is_file():
            record["violations"].append(name+": missing successful publication")
            return None
        rows = observe(dest)
        row.update(sha256=digest(dest), reads=rows, exact_cache=(cache in rows))
        non_cache = [s for s in rows if s.startswith("runtime ") and not s.startswith("runtime NOTE 4 1671982262 ")]
        if sorted(non_cache) != sorted(retained):
            record["violations"].append(name+": changed GNU property or build ID")
        cache_rows = [s for s in rows if s.startswith("runtime NOTE 4 1671982262 ")]
        if cache_rows != ([cache] if want_cache else []):
            record["violations"].append(name+": unexpected live cache descriptor")
        if name == "bare" and row["sha256"] != DISTRO:
            record["violations"].append("bare: input changed")
        if "--set-rpath" in argv:
            path_read = run([*editor_cmd, "--print-rpath", dest])
            row["path_read"] = path_read
            if path_read != dict(status=0, stdout=directory+"\n", stderr=""):
                record["violations"].append(name+": incorrect published run path")
        return dest

    edit("bare", original, ["--build-resolution-cache"])
    first = edit("set", original, ["--set-rpath", directory])
    edit("compound", original, ["--set-rpath", directory, "--build-resolution-cache"], True)
    if first:
        edit("sequential", first, ["--build-resolution-cache"], True)
    if args.prepared:
        src = args.prepared.resolve()
        if directory == DEFAULT_DIRECTORY and digest(src) != PREPARED:
            raise ValueError("the prepared input differs from the pinned upstream SET result")
        if run([*editor_cmd, "--print-rpath", src])["stdout"] != directory+"\n":
            raise ValueError("prepared input has another RUNPATH")
        edit("conditioned", src, ["--build-resolution-cache"], True)
    record["violations"].extend(name+": case absent" for name in args.require if name not in record["cases"])
    return record


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("editor", "package", "sysroot", "qemu", "receipt"):
        p.add_argument(name, type=Path)
    p.add_argument("--prepared", type=Path, help="pinned C++-SET output for the independent BUILD")
    p.add_argument("--observer", type=Path, help="x86-64 executable built from adjacent observe.c")
    p.add_argument("--cc", default="x86_64-linux-gnu-gcc")
    p.add_argument("--cc-arg", action="append", default=[])
    p.add_argument("--editor-prefix", action="append", default=[], help="repeat for command and arguments")
    p.add_argument("--work-parent", type=Path, help="parent visible to an external editor prefix")
    p.add_argument("--directory", default=DEFAULT_DIRECTORY)
    p.add_argument("--require", choices=["bare","set","compound","sequential","conditioned"], action="append", default=[])
    a = p.parse_args()
    if a.work_parent:
        a.work_parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="zlib-guest-", dir=a.work_parent) as tmp:
        result = check(a, Path(tmp).resolve())
    a.receipt.write_text(json.dumps(result, indent=2)+"\n")
    if result["violations"]:
        raise SystemExit("\n".join(result["violations"]))
