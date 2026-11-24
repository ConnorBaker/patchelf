"""Measure ordinary --output against GNU split-debug, stripped and sectionless products."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import stat
import subprocess
import tempfile

STAMP = 946684800_000000000
SENTINEL = b"prior destination\n"
KINDS = ("full", "stripped", "linked", "debug", "sectionless")
FLAGS = ("--print-os-abi", "--print-needed", "--print-rpath", "--print-soname", "--print-interpreter")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def invoke(args, **kwargs):
    env = {
        k: v
        for k, v in os.environ.items()
        if k not in ("LD_LIBRARY_PATH", "LD_PRELOAD", "LD_DEBUG", "PATCHELF_DEBUG")
    }
    env.update(LC_ALL="C", DEBUGINFOD_URLS="")
    p = subprocess.run(args, capture_output=True, text=True, env=env, **kwargs)
    return {"status": p.returncode, "stdout": p.stdout, "stderr": p.stderr}


def meta(path):
    if not path.exists():
        return None
    s = path.stat()
    return {
        "sha256": digest(path),
        "size": s.st_size,
        "inode": s.st_ino,
        "mode": oct(stat.S_IMODE(s.st_mode)),
        "mtime_ns": s.st_mtime_ns,
    }


def stamp(path):
    os.utime(path, ns=(STAMP, STAMP))


def gdb(binary, symbol, directory):
    p = invoke(
        [
            "gdb",
            "-nx",
            "-batch",
            "-iex",
            "set debuginfod enabled off",
            "-iex",
            f"set debug-file-directory {directory}",
            "-ex",
            f"file {binary}",
            "-ex",
            f"info line {symbol}",
        ]
    )
    return p


def filesystem_cases(editor, original, parent):
    rows = {}

    def short_file():
        resource.setrlimit(resource.RLIMIT_FSIZE, (1024, 1024))
        signal.signal(signal.SIGXFSZ, signal.SIG_IGN)

    for label in (
        "existing",
        "readonly",
        "directory",
        "missing-parent",
        "symlink",
        "hardlink",
        "same-path",
        "partial-write",
    ):
        work = parent / label
        work.mkdir()
        src = work / "input"
        shutil.copyfile(original, src)
        src.chmod(0o550 if label not in ("same-path", "hardlink") else 0o750)
        stamp(src)
        dest = work / "output"
        aliased = label in ("hardlink", "same-path")
        target = None
        if label == "directory":
            dest.mkdir()
        elif label == "missing-parent":
            dest = work / "absent" / "output"
        elif label == "hardlink":
            os.link(src, dest)
        elif label == "same-path":
            dest = src
        else:
            if label == "symlink":
                target = work / "target"
                dest.symlink_to(target)
            dest.write_bytes(SENTINEL)
            dest.chmod(0o444 if label == "readonly" else 0o640)
            stamp(dest)
        src_before = meta(src)
        before = None if dest.is_dir() else meta(dest)
        p = invoke(
            [editor, "--output", dest, src],
            umask=0o027,
            preexec_fn=short_file if label == "partial-write" else None,
        )
        after = None if dest.is_dir() else meta(dest)
        rows[label] = {
            "command": p,
            "original_before": src_before,
            "original_after": meta(src),
            "before": before,
            "after": after,
            "destination_directory": dest.is_dir(),
            "destination_symlink": dest.is_symlink(),
        }
        if label in ("readonly", "directory", "missing-parent"):
            assert p["status"] == 1 and before == after, rows[label]
        elif label == "partial-write":
            assert p["status"] == 1 and after["size"] == 1024 and dest.read_bytes() == src.read_bytes()[:1024]
        else:
            assert p["status"] == 0 and before["inode"] == after["inode"] and before["mode"] == after["mode"]
            assert after["sha256"] == src_before["sha256"] and after["mtime_ns"] != STAMP
        if not aliased:
            assert meta(src) == src_before
        if target is not None:
            assert dest.is_symlink() and meta(target) == after
    return rows


def consumers(work, outputs):
    results = {}
    for shape in ("full", "stripped", "linked", "sectionless"):
        app = outputs / ("app." + shape)
        if not app.exists():
            continue
        initial = outputs / ("build-" + shape)
        lib = initial / "lib"
        lib.mkdir(parents=True)
        program = initial / "app"
        shutil.copy2(app, program)
        shutil.copy2(outputs / ("dso." + shape), lib / "liboutput-example.so.1")
        moved = outputs / ("moved-" + shape)
        initial.rename(moved)
        got = invoke([moved / "app"])
        assert (got["status"], got["stdout"]) == (0, "provider 73\n")
        (moved / "lib/liboutput-example.so.1").rename(moved / "lib/away")
        miss = invoke([moved / "app"])
        assert miss["status"] == 127 and "liboutput-example.so.1" in miss["stderr"]
        results[shape] = {"moved": got, "withdrawn": miss}
    # The copied split-debug files have the names recorded in .gnu_debuglink.
    for name, symbol, source in (("app", "main", "main.c"), ("dso", "relocationValue", "library.c")):
        dbg = outputs / (name + ".debug")
        alone = gdb(dbg, symbol, outputs / "empty")
        paired = gdb(outputs / (name + ".linked"), symbol, outputs / "empty")
        dbg.rename(outputs / (name + ".hidden"))
        missing = gdb(outputs / (name + ".linked"), symbol, outputs / "empty")
        (outputs / (name + ".hidden")).rename(dbg)
        assert all(source in res["stdout"] for res in (alone, paired))
        assert source not in missing["stdout"]
        results[name + "_debug"] = {"companion": alone, "attached": paired, "withdrawn": missing}
    return results


def main(editor, reference, installed, debug):
    with tempfile.TemporaryDirectory(prefix="output-gnu-") as directory:
        work = Path(directory)
        subprocess.run(["sh", Path(__file__).with_name("fixtures.sh")], cwd=work, check=True)
        assert installed.is_file() and debug.is_file()
        shutil.copyfile(installed, work / "system.libm")
        shutil.copyfile(debug, work / "system.debug")
        build_id = re.search(r"Build ID: ([0-9a-f]+)", invoke(["readelf", "-nW", installed])["stdout"])[1]
        inputs = [work / (kind + "." + variant) for kind in ("app", "dso") for variant in KINDS]
        inputs.extend(work / n for n in ("object.o", "system.libm", "system.debug"))
        names = {}
        for f in inputs:
            stamp(f)
            hdr = invoke(["readelf", "-hW", f])["stdout"]
            names[f.name] = {
                "sha256": digest(f),
                "bytes": f.stat().st_size,
                "mode": oct(stat.S_IMODE(f.stat().st_mode)),
                "mtime_ns": f.stat().st_mtime_ns,
                "type": re.search(r"Type:\s+(\w+)", hdr)[1],
                "section_count": int(re.search(r"Number of section headers:\s+(\d+)", hdr)[1]),
            }
        result = {
            "build_id": build_id,
            "inputs": names,
            "runs": {},
            "install_paths": [str(installed), str(debug)],
        }
        for key, tool in (("upstream", reference), ("selected", editor)):
            outs = work / key
            outs.mkdir()
            by_name = {}
            for src in inputs:
                before = meta(src)
                out = outs / src.name
                p = invoke([tool, "--output", out, src], umask=0o027)
                state = meta(out)
                assert meta(src) == before
                if p["status"] == 0:
                    assert (
                        state["mode"] == "0o750"
                        and state["sha256"] == before["sha256"]
                        and state["mtime_ns"] != STAMP
                    )
                else:
                    assert p["status"] == 1 and state is None
                queries = {flag: invoke([tool, flag, src]) for flag in FLAGS}
                if out.exists():
                    assert all(invoke([tool, flag, out]) == answer for flag, answer in queries.items())
                bare = invoke([tool, src])
                assert meta(src) == before
                combined = outs / ("list-" + src.name)
                combined.write_bytes(SENTINEL)
                combined.chmod(0o640)
                stamp(combined)
                initial = meta(combined)
                listed = invoke([tool, "--print-needed", "--output", combined, src])
                final = meta(combined)
                if listed["status"] == 0:
                    assert listed == queries["--print-needed"]
                    assert final["sha256"] == before["sha256"] and final["mtime_ns"] != STAMP
                    assert final["inode"] == initial["inode"] and final["mode"] == initial["mode"]
                else:
                    assert final == initial
                by_name[src.name] = {
                    "copy": p,
                    "output": state,
                    "source_unchanged": True,
                    "queries": queries,
                    "no_flags": bare,
                    "list_to_existing": {"command": listed, "before": initial, "after": final},
                }
            effects = filesystem_cases(tool, work / "app.full", outs)
            uses = consumers(work, outs)
            symdir = outs / "symbols"
            build_path = symdir / ".build-id" / build_id[:2] / (build_id[2:] + ".debug")
            build_path.parent.mkdir(parents=True)
            shutil.copy2(outs / "system.debug", build_path)
            live = gdb(outs / "system.libm", "__sin", symdir)
            build_path.unlink()
            lost = gdb(outs / "system.libm", "__sin", symdir)
            assert "s_sin.c" in live["stdout"] and "s_sin.c" not in lost["stdout"]
            call = invoke([work / "call", outs / "system.libm"])
            assert call["stdout"] == "1 " + str(outs / "system.libm") + "\n"
            uses["installed_libm"] = {"cos_zero": call, "with_debug": live, "without_debug": lost}
            result["runs"][key] = {
                "binary_sha256": digest(tool),
                "artifacts": by_name,
                "file_effects": effects,
                "consumers": uses,
            }
        return json.loads(json.dumps(result).replace(directory, "<work>"))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ("editor", "reference", "installed_libm", "installed_debug", "receipt"):
        p.add_argument(arg, type=Path)
    a = p.parse_args()
    data = main(
        a.editor.resolve(), a.reference.resolve(), a.installed_libm.resolve(), a.installed_debug.resolve()
    )
    a.receipt.write_text(json.dumps(data, indent=2) + "\n")
