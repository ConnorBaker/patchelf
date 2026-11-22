"""Compare CLI stdout, diagnostics and complete results on case 61's live GNU DSO."""
import argparse
import gzip
import hashlib
import json
import os
import struct
import subprocess
from pathlib import Path

SOURCE = "7a53c74723f3b0125bf7fb044e95654a0b43e1d4:lean/tests/cases/61-cli-program-roles.sh"


def digest(b):
    return hashlib.sha256(b).hexdigest()


def fixtures(scratch, tool):
    script = subprocess.check_output(["git", "-C", Path(__file__).parent, "show", SOURCE], text=True)
    script = script.split("python3 - <<'PY'\n", 1)[1]
    defs = script[:script.index("with tempfile.TemporaryDirectory()")]
    setup = script[script.index("    # The section's entries end at DT_NULL."):script.index("    for tail in (-1,0,1,15,16)")]
    scope = {"root": scratch, "src": scratch / "wide"}
    # This uses only the frozen suite's compiler fixture, parser and glibc probe.
    # The fixture constructor itself does not run the editor.
    os.environ["PATCHELF_BIN"] = str(tool)
    exec(compile(defs + "\nif True:\n" + setup, SOURCE, "exec"), scope)
    for tail in (-1, 0, 1, 15, 16):
        buf = bytearray(scope["b"])
        end = scope["stop"] + tail
        struct.pack_into("<QQ", buf, scope["e"].po + scope["dynph"] * 56 + 32, end, end)
        (scratch / f"tail{tail}").write_bytes(buf)
    return scope["live"]


def sample(exe, args, src, out, live=None):
    original = src.read_bytes()
    sentinel = b"unchanged destination"
    out.write_bytes(sentinel)
    proc = subprocess.run([exe, *args, "--output", out, src], capture_output=True)
    assert src.read_bytes() == original
    b = out.read_bytes()
    result = {"status": proc.returncode, "stdout": proc.stdout.decode(), "stderr": proc.stderr.decode().replace(str(out.parent), "<scratch>"),
              "bytes": len(b), "sha256": digest(b), "preserved": b == sentinel}
    if proc.returncode == 0 and live:
        result["glibc"] = live(out)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("candidate", "baseline", "scratch"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--fixtures-only", action="store_true")
    a = parser.parse_args()
    w = a.scratch.resolve()
    w.mkdir(exist_ok=True)
    live = fixtures(w, a.candidate)
    if a.fixtures_only:
        return
    out = w / "out"
    proof = {"source": SOURCE, "inputs": {p.name: digest(p.read_bytes()) for p in [w/"wide", *sorted(w.glob("tail*"))]}, "setter": {}, "families": {}}
    for tail in (-1, 0, 1, 15, 16):
        src = w / f"tail{tail}"
        args = ["--set-rpath", "/x"]
        plain = sample(a.baseline, args, src, out, live)
        assert sample(a.candidate, args, src, out, live) == plain
        old = sample(a.baseline, ["--print-rpath", *args], src, out, live)
        queries = {}
        failed_print = sample(a.baseline, ["--print-rpath"], src, out) if tail < 0 else None
        for label, action in [("prefix", ["--print-rpath", *args]), ("postfix", [*args, "--print-rpath"]),
                              ("twice", ["--print-rpath", *args, "--print-rpath"])]:
            got = sample(a.candidate, action, src, out, live)
            expected = {**plain, "stdout": "/old\n"} if tail >= 0 else failed_print
            assert got == expected, (tail, label, got, expected)
            queries[label] = got
        if tail < 0:
            assert plain["status"] != 0 and "unterminated" in plain["stderr"] and plain["preserved"]
        else:
            assert plain["status"] == 0 and plain["glibc"] == [47, [[29, "/x"]]]
        proof["setter"][str(tail)] = {"plain": plain, "oldPair": old, "paired": queries}
    for label, args in [("add", ["--add-needed", "libc.so.6"]), ("positionalAdd", ["add-needed", "libc.so.6"]),
                        ("soname", ["--set-soname", "name.so"]), ("shrinkSet", ["--shrink-rpath", "--print-rpath", "--set-rpath", "/x"]),
                        ("twoQueries", ["--print-rpath", "--set-rpath", "/x", "--print-needed"])]:
        before = sample(a.baseline, args, w/"wide", out, live)
        after = sample(a.candidate, args, w/"wide", out, live)
        assert before == after, (label, before, after)
        proof["families"][label] = after
    src = w/"tail0"
    for name, extra in [("force", ["--force-rpath"]), ("noClobber", ["--no-clobber-old-sections"])]:
        plain = sample(a.candidate, [*extra, "--set-rpath", "/x"], src, out, live)
        pair = sample(a.candidate, [*extra, "--print-rpath", "--set-rpath", "/x"], src, out, live)
        assert pair == {**plain, "stdout": "/old\n"}, (name, plain, pair)
        proof[name] = pair
    output = w/"missing-parent"/"dest"
    fail = subprocess.run([a.candidate, "--print-rpath", "--set-rpath", "/x", "--output", output, src], capture_output=True)
    assert fail.returncode != 0 and fail.stdout == b"/old\n" and not output.exists()
    proof["writeError"] = {"status": fail.returncode, "stdout": fail.stdout.decode(), "stderr": fail.stderr.decode().replace(str(w), "<scratch>")}
    repo = Path(subprocess.check_output(["git", "-C", Path(__file__).parent, "rev-parse", "--show-toplevel"], text=True).strip())
    warning = w/"warning"
    warning.write_bytes(gzip.decompress((repo/"research/production-cli-parity/invalid-elf/needed-views/print-effects/unnamed-section.elf.gz").read_bytes()))
    plain = sample(a.baseline, ["--set-rpath", "/x"], warning, out)
    pair = sample(a.candidate, ["--set-rpath", "/x", "--print-rpath"], warning, out)
    original_path = subprocess.check_output([a.baseline, "--print-rpath", warning]).decode()
    assert plain["status"] == 0 and plain["stderr"].count("symbol table entry refers to an unnamed section") == 1
    assert pair == {**plain, "stdout": original_path}
    # A destination failure occurs before the warning.
    failed = subprocess.run([a.candidate, "--print-rpath", "--set-rpath", "/x", "--output", w, warning], capture_output=True)
    assert failed.returncode != 0 and failed.stdout.decode() == original_path and b"unnamed section" not in failed.stderr
    proof["warning"] = {"source": digest(warning.read_bytes()), "query": original_path, "plain": plain, "paired": pair,
                        "writeError": failed.stderr.decode().replace(str(w), "<scratch>")}
    if a.upstream:
        cmd = ["--print-rpath", "--set-rpath", "/x", "--print-rpath"]
        proof["reference"] = sample(a.upstream, cmd, src, out, live)
        assert proof["reference"]["stdout"] == "/old\n" and proof["reference"]["glibc"] == [47, [[29, "/x"]]]
    print(json.dumps(proof, indent=2))


if __name__ == "__main__":
    main()
