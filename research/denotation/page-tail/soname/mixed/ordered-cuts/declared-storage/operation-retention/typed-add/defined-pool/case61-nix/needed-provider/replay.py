"""Compare runtime needs of the same physical hash under two actual consumers."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent / "replay.py"))
RECEIPT = HERE.parents[1] / "combined-publication/terminal-load/results.json.gz"


def collect(work, scanner, tools, subjects):
    sha = lambda data: hashlib.sha256(data).hexdigest()
    assert sha(scanner.read_bytes()) == PARENT["SCANNER"]
    store = Path(PARENT["store"])
    key = store.name[:32]
    suffix = store.name[33:]
    version = subprocess.check_output([store / "bin/nix", "--version"], text=True).strip()
    assert version == "nix (Nix) 2.36.0pre20261113_602cd88"
    assert (
        subprocess.check_output([tools / "nix-store", "--query", "--hash", store], text=True).strip()
        == "sha256:0h868pbj5nih7n6saq2v6m4lz6nawbzyvnbkzk5z3040yykmcwaw"
    )
    native = json.load(gzip.open(RECEIPT))
    rows = native["nix"]["cases"]
    # Regenerate every published semantic input and full output for the
    # consumer replay, matching the public Main receipt before using bytes.
    _, _, _, va = PARENT["make"](work, 0, True)
    source, _, _, va2 = PARENT["make"](work, va, True)
    assert va == va2
    _, affine = PARENT["image"](source, PARENT["TEST"], old_spelling=PARENT["literal"])
    split = PARENT["split_file"](affine, va)
    changed = bytearray(split)
    elf = PARENT["Elf"](changed)
    _, pool = elf.sh[b".dynstr"]
    dyn = elf.ph[elf.which(2)]
    at = next(
        struct.unpack_from("<Q", changed, n + 8)[0]
        for n in range(dyn[2], dyn[2] + dyn[5] - 15, 16)
        if struct.unpack_from("<Q", changed, n)[0] == 29
    )
    assert changed[pool[4] + at : pool[4] + at + 3] == b"/x\0"
    changed[pool[4] + at + 1] = ord("y")
    pairs = {
        "cross-source": (source, affine),
        "cross-split": (split, split),
        "cross-split-edit": (split, bytes(changed)),
    }
    stage = work / "packaged"
    stage.mkdir()
    provider = stage / "view" / store.name / "bin/nix"
    provider.parent.mkdir(parents=True)
    shutil.copy2(store / "bin/nix", provider)
    checks = {}
    for name, (src, out) in pairs.items():
        prior = rows[name]
        assert sha(src) == prior["source"]["sha"] and sha(out) == prior["output"]["sha"]
        if subjects is not None:
            assert (
                src == (subjects / (name + ".in")).read_bytes()
                and out == (subjects / (name + ".out")).read_bytes()
            )
        (stage / name).write_bytes(out)
        checks[name] = {
            "source": sha(src),
            "output": sha(out),
            "runpath": prior["output"]["path"],
            "scanner": subprocess.check_output(
                [scanner, stage / name, store.name], text=True
            ).splitlines(),
        }
        assert checks[name]["scanner"] == ([store.name] if name == "cross-source" else [])
    moved = work / "relocated"
    stage.rename(moved)

    def use(mode, subject, root):
        proc = subprocess.run(
            [sys.executable, HERE / "consumer.py", mode, moved / subject, root, suffix, "bin/nix"],
            capture_output=True,
            text=True,
        )
        return {"exit": proc.returncode, "lines": proc.stdout.strip().splitlines()}

    for name in pairs:
        record = checks[name]
        record["system"] = use("command", name, store.parent)
        record["relocatedView"] = use("command", name, moved / "view")
        assert record["system"] == record["relocatedView"] == {"exit": 0, "lines": [key, version]}
    (moved / "view" / store.name).rename(moved / "withdrawn-provider")
    for name in pairs:
        record = checks[name]
        record["withdrawnReturns"] = use("bytes", name, moved / "view")
        record["withdrawnExecutes"] = use("command", name, moved / "view")
        assert record["withdrawnReturns"] == {"exit": 0, "lines": [key]}
        assert record["withdrawnExecutes"] == {"exit": 44, "lines": [key]}
    return {
        "systemCandidate": str(store),
        "providerWrapperSHA": sha((store / "bin/nix").read_bytes()),
        "checkedAgainstBorrowedOrdinaryFiles": subjects is not None,
        "registeredCandidateScanner": checks,
        "privateStore": runpy.run_path(str(HERE / "private.py"))["collect"](work, tools, scanner),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["scanner", "nix_bin"]:
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--subjects", type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="live-store-consumer-") as tmp:
        print(json.dumps(collect(Path(tmp), args.scanner, args.nix_bin, args.subjects), indent=2))
