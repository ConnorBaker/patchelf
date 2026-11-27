"""Read the selected section and its local section symbol after the actual compound edit."""
import argparse
import hashlib
import json
import re
import runpy
import shlex
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
REF = "2b4b49d36b62690860414dd127f567be4f1f3208"
REQUEST = "/lib/ld-linux-aarch64.so.1"
RUNPATH = "/foo:/bar:/xxxxxxxxxxxxxxx"


def output(*args):
    return subprocess.check_output(args, text=True)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def reading(file):
    sections_read = subprocess.run(["readelf", "-SW", file], check=True, capture_output=True, text=True)
    sections = sections_read.stdout
    row = re.search(r"\[\s*(\d+)\]\s+\.interp\s+PROGBITS\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)", sections)
    number, va, pos, size = row.groups()
    va, pos, size = (int(x, 16) for x in (va, pos, size))
    pattern = rf"^\s*\d+:\s+([0-9a-f]+)\s+\d+\s+SECTION\s+LOCAL\s+\S+\s+{number}\s+\.interp\s*$"
    symbols_read = subprocess.run(["readelf", "-sW", file], check=True, capture_output=True, text=True)
    values = [int(x, 16) for x in re.findall(pattern, symbols_read.stdout, re.M)]
    payload = file.read_bytes()[pos:pos + size]
    diagnostics = sorted(set((sections_read.stderr + symbols_read.stderr).splitlines()))
    return va, values, payload, diagnostics


def compare(editor, alias=None, require_section_symbols=False):
    cases = json.loads((ROOT / "editor/tests/upstream-suite.json").read_text())["official_prebuilt_sources"]["cases"]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        upstream = work / "upstream"
        for name in ("patchelf.cc", "patchelf.h", "elf.h"):
            (work / name).write_bytes(subprocess.check_output(["git", "-C", ROOT, "show", f"{REF}:src/{name}"]))
        subprocess.run(["c++", "-std=c++17", "-O0", "-D_FILE_OFFSET_BITS=64", work / "patchelf.cc", "-o", upstream], check=True)
        print("Lean native", digest(editor))
        for name, receipt in cases.items():
            src = ROOT / "tests/no-rpath-prebuild" / name
            assert digest(src) == receipt["source_sha256"]
            original_va, original_symbols, _, original_diagnostics = reading(src)
            if require_section_symbols:
                assert original_symbols, name
            if not original_symbols:
                print(name, "no local .interp section symbol")
                continue
            assert all(val == original_va for val in original_symbols)
            report = [f"source {original_va:#x}"]
            if original_diagnostics:
                report.append("source " + " / ".join(original_diagnostics))
            for label, tool in (("upstream", upstream), ("Lean", editor)):
                dest = work / "out"
                args = shlex.split(receipt["compound"])[1:-1]
                subprocess.run([tool, *args, "--output", dest, src], check=True)
                assert output(tool, "--print-interpreter", dest).rstrip("\n") == REQUEST
                assert output(tool, "--print-rpath", dest).rstrip("\n") == RUNPATH
                addr, values, data, diagnostics = reading(dest)
                assert len(values) == len(original_symbols) and data == REQUEST.encode() + b"\x00"
                if tool == upstream or require_section_symbols:
                    assert all(v == addr for v in values), (name, label, addr, values)
                report.append(f"{label} section {addr:#x}, symbols " + ",".join(hex(v) for v in values))
                if diagnostics:
                    report.append(label + " " + " / ".join(diagnostics))
                if tool == editor:
                    report.append("historical compound bytes " + str(digest(dest) == receipt["after_compound_sha256"]))
            print(name, *report, sep=" | ")
            if alias is not None and name == "no-rpath-i386":
                runpy.run_path(str(Path(__file__).with_name("symbol-alias.py")))["exercise"](
                    ROOT,work,src,args,upstream,editor,Path(alias).resolve() if alias else None)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("editor", type=Path)
    cli.add_argument("--symbol-alias", nargs="?", const="", metavar="CANDIDATE",
                     help="also run the i386 subscribers and optionally a new editor")
    cli.add_argument("--require-section-symbols", action="store_true",
                     help="require each Lean output symbol to follow the elected section")
    opts = cli.parse_args()
    compare(opts.editor.resolve(), opts.symbol_alias, opts.require_section_symbols)

