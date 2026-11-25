"""Compare long first paths through an installed zlib package and programs reading their headers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "editor/tests").is_dir())
ROLES = HERE.parents[2] / "version-meaning/replacement/roles"
sys.path.insert(0, str(ROLES))
import pages

HEADER = HERE.parents[1] / "header-reader"
GUEST = runpy.run_path(str(ROOT / "editor/tests/program_headers.py"))
ENV = pages.version["h"]["FIXED"]
sha = pages.sha
NATIVES = {"split": "5258de2cf7bf5d1a4175ccb343c72ffeb79ad4e7dcb04c7da3b6048f1ca3439e",
           "preview": "b929868c47d86d20dd1f38e62c26192eb387b12c944dfdf5c2015c8a5f816fe2"}


def run(*cmd, env=ENV, **kwargs):
    return subprocess.run(cmd, env=env, capture_output=True, **kwargs)


def search_path(length):
    paths = []
    final = "$ORIGIN/../lib"
    while length - len(":".join([*paths, final])) > 58:
        paths.append("$ORIGIN/../missing" + str(len(paths)))
    extra = length - len(":".join([*paths, final])) - 1
    prefix = "$ORIGIN/../"
    paths.append(prefix + "q" * (extra - len(prefix)))
    path = ":".join([*paths, final])
    assert len(path) == length and all(p.startswith(prefix) and len(p) < 64 for p in path.split(":"))
    return path


def edit(tool, source, dest, path, force, expected):
    initial = sha(source)
    args = (["--force-rpath"] if force else []) + ["--set-rpath", path]
    marker = b"previously published"
    files = []
    for printed in (False, True):
        dest.write_bytes(marker)
        result = run(tool, *args, *(["--print-rpath"] if printed else []), "--output", dest, source)
        assert result.returncode == int(not expected), (source.name, tool, len(path), result.stderr)
        assert result.stdout == (b"\n" if printed else b"")
        assert sha(source) == initial
        if expected:
            assert result.stderr == b""
            files.append(sha(dest))
            assert run(tool, "--print-rpath", dest, check=True).stdout == path.encode() + b"\n"
        else:
            assert dest.read_bytes() == marker and result.stderr == b"patchelf: no suitable startup DYNAMIC mapping\n"
    if expected:
        assert files[0] == files[1]
        dest.chmod(0o755)
        return {"file": files[0], "bytes": dest.stat().st_size}
    return {"refusal": result.stderr.decode().strip(), "preserved_destination": True}


def audit_library(work):
    text = GUEST["GUEST"].split("int main(void)",1)[0] + """
__attribute__((constructor)) static void audit(void) {
    if (dl_iterate_phdr(check, 0) != 1) _exit(101);
}
"""
    source = work / "active.c"
    source.write_text(text)
    lib = work / "active.so"
    run("cc", "-fPIC", "-shared", "-O2", source, "-o", lib, check=True)
    return lib


def process(exe, root, audit, expected, competing=False):
    env = ENV | {"LD_PRELOAD": str(audit), "LD_DEBUG": "bindings"}
    if competing:
        env["LD_LIBRARY_PATH"] = str(root / "old")
    p = run(exe, env=env)
    if expected is None:
        assert p.returncode == 127 and b"libPz.so" in p.stderr and not p.stdout
        return {"status": 127}
    name, version = expected
    assert (p.returncode, p.stdout) == (0, f"42 {version} relocated package\n".encode()), p.stderr[-1200:]
    prefix = f"binding file {exe} [0] to "
    calls = {}
    for symbol, suffix in [("uncompress2", " [ZLIB_1.2.9]"), ("zlibVersion", "")]:
        end = f"[0]: normal symbol `{symbol}'" + suffix
        target, = [row.split(prefix)[1].split(" [0]:")[0] for row in p.stderr.decode().splitlines()
                   if prefix in row and row.endswith(end)]
        assert Path(target).samefile(root / name / "libPz.so")
        calls[symbol + suffix] = name + "/libPz.so"
    return {"status": 0, "stdout": p.stdout.decode().strip(), "bindings": calls}


def installed(work, fixture, tools, audit):
    src = fixture / "zlib-first"
    assert sha(src) == "ecc9a8d197de7aa50a85952b01b4a1dc7e0dc80a9ce01abf6497cb33b055e437"
    old, new = ("old", "1.3"), ("lib", "1.3.2")
    records = {}
    for n in (205, 2099, 2788, 2789, 8192):
        path = search_path(n)
        for force in (False, True):
            for name, tool in tools.items():
                pack = work / "prefix"
                shutil.copytree(fixture / "installed", pack)
                (pack / "bin").mkdir()
                dest = pack / "bin/application"
                want = name == "split" or n <= 2788
                row = edit(tool, src, dest, path, force, want)
                records[f"{name}-{'rpath' if force else 'runpath'}-{n}"] = row
                if want:
                    tags = run("readelf", "-dW", dest, check=True).stdout
                    assert (b"(RPATH)" in tags) == force and (b"(RUNPATH)" in tags) != force
                    row["installed"] = process(dest, pack, audit, new)
                    moved = work / "relocated"
                    pack.rename(moved)
                    pack, dest = moved, moved / "bin/application"
                    row["moved"] = process(dest, pack, audit, new)
                    row["both"] = process(dest, pack, audit, new if force else old, True)
                    private = pack / "lib/libPz.so"
                    private.rename(pack / "withdrawn")
                    row["neither"] = process(dest, pack, audit, None)
                    row["competitor_only"] = process(dest, pack, audit, old, True)
                    (pack / "withdrawn").rename(private)
                    row["restored"] = process(dest, pack, audit, new)
                    phoff, hdrs = GUEST["headers"](dest)
                    row["phoff"], row["phnum"] = phoff, len(hdrs)
                shutil.rmtree(pack)
    return {"source": sha(src), "providers": {p: sha(fixture / "installed" / p / "libPz.so") for p in ("lib", "old")},
            "original_without_provider_exit": run(src).returncode, "rows": records}


def fixed_byte(file, va):
    raw = file.read_bytes()
    _, headers = GUEST["headers"](file)
    origins = set()
    for size in pages.PAGES:
        loads = [p for p in headers if p[0] == 1]
        if any(p[2] % size != p[3] % size for p in loads):
            continue
        elected = [p for p in loads if p[6] and p[3] // size <= va // size <= (p[3]+p[6]-1) // size][-1]
        assert elected[1] & 4 and (elected[5] == elected[6] or va < elected[3] + elected[5])
        origins.add(elected[2]//size*size + va-elected[3]//size*size)
    offset, = origins
    return offset, raw[offset]


def header_readers(work, fixture, tools, audit):
    temp = work / "header"
    (temp / "scratch/verdef-relocate").mkdir(parents=True)
    src = temp / "scratch/verdef-relocate/vexe-lld"
    dest = temp / "edited"
    shutil.copy2(HEADER / "main.c", temp / "vexe.c")
    shutil.copy2(fixture / "vexe.map", temp / "vexe.map")
    records = {}
    for label, va in {"eh_phoff":0x200020, "eh_phoff_byte2":0x200022,
                      "eh_phnum":0x200038, "eh_phnum_high":0x200039, "old_load_offset":0x200128,
                      "adjacent":0x200127, "alias":0x220128}.items():
        (temp / "watch.S").write_text(f'.global watched\n.hidden watched\n.type watched,%object\n.set watched,{va:#x}\n'
                                      '.size watched,1\n.section .note.GNU-stack,"",%progbits\n')
        run("cc","-O0","-no-pie","-fno-pie","-fuse-ld=lld","-rdynamic","-Wl,--version-script=vexe.map",
            "-o","scratch/verdef-relocate/vexe-lld","vexe.c","watch.S",cwd=temp,check=True)
        off, old = fixed_byte(src, va)
        env = ENV | {"LD_PRELOAD":str(audit)}
        p = run(src, str(old), env=env, check=True)
        assert p.stdout == f"42 {old}\n".encode() and not p.stderr
        row = records[label] = {"source":sha(src),"va":va,"original_offset":off,"original_byte":old,"out":{}}
        for n in (205,8192):
            for name,tool in tools.items():
                want = name == "split" or n == 205
                edited = row["out"][f"{name}-{n}"] = edit(tool,src,dest,search_path(n),False,want)
                if not want:
                    continue
                offset, value = fixed_byte(dest, va)
                p = run(dest, str(old), env=env)
                assert (p.returncode,p.stdout,p.stderr) == (int(value!=old),f"42 {value}\n".encode(),b"")
                phoff, headers = GUEST["headers"](dest)
                active, = [r for r in headers if r[0] == 6]
                edited.update(origin=offset, observed=value, exit=p.returncode, phoff=phoff,
                              phnum=len(headers), phdr_va=active[3])
                if label == "adjacent" and name == "split" and n == 8192:
                    buf = bytearray(dest.read_bytes())
                    idx, = [i for i,r in enumerate(headers) if r[0] == 6]
                    struct.pack_into("<Q", buf, phoff+idx*56+40, active[6]-1)
                    dest.write_bytes(buf)
                    bad = run(dest, str(old), env=env)
                    assert bad.returncode == 101 and not bad.stdout
                    edited["short_phdr_memsz_exit"] = bad.returncode
    return records


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("split", type=Path)
    parser.add_argument("upstream", type=Path, help="pinned upstream fixture-building editor")
    parser.add_argument("--fixtures", type=Path, help="reuse the real zlib fixture built by roles/pages.py")
    opts = parser.parse_args()
    tools = {"split":opts.split.resolve(), "preview":ROOT/"editor/.lake/build/bin/patchelf-page-preview"}
    assert {n:sha(f) for n,f in tools.items()} == NATIVES
    with TemporaryDirectory(prefix="patchelf-split-package-controls-") as temp:
        w = Path(temp)
        fixture = opts.fixtures.resolve() if opts.fixtures else pages.fixtures(w/"source",opts.upstream.resolve())
        audit = audit_library(w)
        result = {"native":NATIVES, "fixture_upstream":sha(opts.upstream), "PHT_auditor_source":sha(w/"active.c"),
                  "PHT_auditor":sha(audit), "search_paths":{n:hashlib.sha256(search_path(n).encode()).hexdigest()
                                                        for n in (205,2099,2788,2789,8192)}}
        result["package"] = installed(w, fixture, tools, audit)
        assert result["package"]["original_without_provider_exit"] == 127
        result["headers"] = header_readers(w,fixture,tools,audit)
        print(json.dumps(result,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
