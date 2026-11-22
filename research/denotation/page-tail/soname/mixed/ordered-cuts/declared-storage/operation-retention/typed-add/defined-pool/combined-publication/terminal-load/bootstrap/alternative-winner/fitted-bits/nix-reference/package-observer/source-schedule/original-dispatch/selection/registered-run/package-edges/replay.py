"""Compare two accepted ELF realizations against a second eligible Nix reference."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
RUN = HERE.parent
SCHEDULE = RUN.parents[2]
PACKAGE = SCHEDULE.parent
REPO = next(p.parent for p in HERE.parents if p.name == "research")
SOURCE = runpy.run_path(str(PACKAGE / "overlap.py"))
PARENT = runpy.run_path(str(RUN / "replay.py"))
REV = "2b4b49d36b62690860414dd127f567be4f1f3208"
TARGET = "/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57"
OTHER = PARENT["KEY"]
KEY = Path(TARGET).name[:32]
REQUEST = "A" * 96


def sha(data):
    return hashlib.sha256(data).hexdigest()


def text(args):
    return subprocess.check_output(args, text=True, stderr=subprocess.PIPE).strip()


def bind(sdk, old, new):
    experiment = json.loads((RUN / "verified.json").read_bytes())
    old_rows = PARENT["manifest"](SCHEDULE / "role-election/reader-factoring/bindings.json.gz")
    new_rows = PARENT["manifest"](RUN.parent / "bindings.json.gz")["modules"] | experiment["bindings"]["addedLeaves"]
    assert sha((sdk / "lean").read_bytes()) == old_rows["sdk"]
    for root, rows in ((old, old_rows["modules"]), (new, new_rows)):
        pending, checked = ["Run"], set()
        while pending:
            n = pending.pop()
            if n not in checked:
                row = rows[n]
                for ext, digest in row["facets"].items():
                    assert sha((root / (n.replace(".", "/") + ext)).read_bytes()) == digest, (n, ext)
                pending.extend(row["direct"])
                checked.add(n)
        assert sha((root / "Run.lean").read_bytes()) == rows["Run"]["source"]


def register(w, data, direct):
    raw = w / "selected.so"
    raw.write_bytes(data)
    stored = text(["nix-store", "--store", "daemon", "--add", raw])
    inherited = text(["nix-store", "--store", "daemon", "-q", "--references", stored]).splitlines()
    assert TARGET not in inherited
    options = ["--store", "daemon", "--eval-store", "daemon", "--option", "substitute", "false",
               "--option", "sandbox", "false", PACKAGE / "package.nix", "--argstr", "elf", stored,
               "--argstr", "target", TARGET, "--argstr", "key", KEY, "--argstr", "shape", "bare",
               "--arg", "enrolled", str(direct).lower()]
    drv = text(["nix-instantiate", *options])
    inputs = text(["nix-store", "--store", "daemon", "-q", "--requisites", drv]).splitlines()
    assert (TARGET in inputs) == direct
    output = Path(text(["nix-build", "--no-out-link", *options]))
    assert (output / "lib.so").read_bytes() == data
    refs = text(["nix-store", "--store", "daemon", "-q", "--references", output]).splitlines()
    nar = subprocess.check_output(["nix-store", "--store", "daemon", "--dump", output])
    assert (KEY.encode() in nar) == (KEY.encode() in data)
    assert refs == ([TARGET] if direct and KEY.encode() in nar else [])
    return dict(path=str(output), nar=sha(nar), inputEligible=direct, references=refs)


def experiment(w, sdk, old, new):
    bind(sdk, old, new)
    obj = w / "input.o"
    asm = w / "input.s"
    asm.write_text(SOURCE["ASSEMBLY"].read_text().replace("EXPORT_NAME", "stub"))
    subprocess.run(["as", asm, "-o", obj], check=True)
    source = w / "original.so"
    old_text = REQUEST + ":" + TARGET + "/lib"
    subprocess.run(["ld", "-s", "-shared", "--hash-style=gnu", "-soname", REQUEST, "-rpath", old_text,
                    obj, "-o", source], check=True)
    assert "(NEEDED)" not in text(["readelf", "-dW", source])
    address = source.read_bytes().index(old_text.encode()) + 45
    for n in ["patchelf.cc", "patchelf.h", "elf.h"]:
        (w / n).write_bytes(subprocess.check_output(["git", "-C", REPO, "show", REV + ":src/" + n]))
    upstream = w / "patchelf"
    subprocess.run(["c++", "-std=c++17", "-O1", w / "patchelf.cc", "-o", upstream], check=True)
    outputs = {"original": source, "upstream": w / "upstream.so"}
    subprocess.run([upstream, "--set-rpath", REQUEST, "--output", outputs["upstream"], source], check=True)
    for name, tier in (("ordinaryFirst", old), ("typedFirst", new)):
        for enrolled in (OTHER, KEY):
            label = name + ("Other" if enrolled == OTHER else "Target")
            output = w / (label + ".so")
            p = PARENT["invoke"](sdk, tier, sdk / "lean", "--run", tier / "Run.lean", "fallback", source,
                                 output, REQUEST, enrolled, str(address), "255")
            assert p.stdout == p.stderr == ""
            outputs[label] = output
    by_file, results = {}, {}
    for label, path in outputs.items():
        data = path.read_bytes()
        digest = sha(data)
        assert OTHER.encode() not in data
        window, fn, runpath = SOURCE["observations"](path, address, "stub")
        assert fn == 42 and window == b"A" * 63 and runpath == (old_text if label == "original" else REQUEST)
        if digest not in by_file:
            yes, no = register(w, data, True), register(w, data, False)
            assert yes["nar"] == no["nar"]
            registered = Path(yes["path"]) / "lib.so"
            assert SOURCE["observations"](registered, address, "stub") == (window, fn, runpath)
            by_file[digest] = dict(eligible=yes, ineligible=no)
        results[label] = dict(sha256=digest, oldPathPresent=old_text.encode() in data, runpath=runpath,
                              nativeReturn=fn, window=window.hex(), registrations=by_file[digest])
    assert results["typedFirstOther"]["oldPathPresent"] and not results["ordinaryFirstOther"]["oldPathPresent"]
    assert results["typedFirstTarget"] == results["ordinaryFirstOther"] == results["ordinaryFirstTarget"]
    assert results["upstream"]["registrations"]["eligible"]["references"] == []
    return dict(upstreamRevision=REV, requested=REQUEST, address=address, mask=255, eligibleTarget=TARGET,
                otherEnrolledKey=OTHER, results=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["sdk", "ordinary", "typed"]:
        parser.add_argument(name, type=Path)
    a = parser.parse_args()
    with TemporaryDirectory() as d:
        result = experiment(Path(d), a.sdk.resolve(), a.ordinary.resolve(), a.typed.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
