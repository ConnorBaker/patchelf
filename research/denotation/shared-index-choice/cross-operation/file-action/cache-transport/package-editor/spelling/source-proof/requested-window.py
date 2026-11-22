"""Move only the surviving RUNPATH reference, then extend the requested NEEDED in place."""
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CONTROL = runpy.run_path(str(HERE.parent / "overlap.py"))
BASE = CONTROL["PARENT"]


def run(lean, revision, source_proof=False):
    repo = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    with TemporaryDirectory(prefix="patchelf-enrolled-needs-") as directory:
        root = Path(directory)
        BASE["fixtures"](repo, root)
        original = (root/"strict").read_bytes()
        _, rows, names = BASE["BASE"]["CACHE"]["sections"](original)
        pool = rows[rows[names.index(b".dynamic")][6]]
        start = pool[4] + 200
        for label in ("independent", "retained", "duplicate"):
            src, proposed, dest = root/"source", root/"proposed", root/"published"
            srcdata = bytearray(original)
            if label != "retained":
                struct.pack_into("<Q", srcdata, CONTROL["RUNPATH"], 0)
            if label == "duplicate":
                last = rows[names.index(b".dynamic")][4] + 26 * 16
                assert struct.unpack_from("<QQ", srcdata, last) == (0x6ffffff9, 4)
                struct.pack_into("<QQ", srcdata, last, 1, 200)
            result = bytearray(srcdata)
            assert result[start:start+14] == b"libother.so\0\0\0"
            result[start:start+14] = b"libother.so:x\0"
            assert sum(i != j for i,j in zip(result, srcdata)) == 2
            src.write_bytes(srcdata)
            proposed.write_bytes(result)
            for file in (src, proposed):
                BASE["loader"](file)
            observations = subprocess.check_output([lean, "-DwarningAsError=true", "--run", HERE/"RequestedWindow.lean",
                                                    src, proposed, label, revision], text=True).strip()
            dest.write_bytes(b"sentinel")
            old = subprocess.run([lean, "--run", BASE["HERE"].parents[1]/"FileRun.lean", "25:47", "25:50",
                                  "--", "--replace-needed", "libother.so", "libother.so:x", "--output", dest, src],
                                 text=True, capture_output=True)
            accepted = revision == "v2" and label == "independent"
            assert old.returncode == (0 if accepted else 1) and not old.stdout and src.read_bytes() == srcdata
            assert dest.read_bytes() == (result if accepted else b"sentinel")
            if accepted:
                BASE["loader"](dest)
            extra = {}
            if source_proof:
                observed = subprocess.check_output([lean, "-DwarningAsError=true", "--run", HERE/"Probe.lean",
                                                    "--one", src], text=True).strip()
                assert ("index 200, sections 28 -> 28" in observed) == accepted, (label, observed)
                extra["original_certificate"] = observed
            print(json.dumps(dict(**extra, case=label, source=BASE["digest"](srcdata), proposal=BASE["digest"](result),
                                  editor=revision, accepted=accepted, diagnostics=old.stderr.strip(), observations=observations,
                                  original_and_proposed_process="both passed"), separators=(",", ":")))


if __name__ == "__main__":
    run(Path(sys.argv[1]), sys.argv[2], "--proof" in sys.argv[3:])
