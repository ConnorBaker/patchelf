"""Cold-build the source-bound candidate and compare every fixed-PATH upstream script."""
import json
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
check = runpy.run_path(str(HERE/"replay.py"))
driver = check["ROOT"]/"research/compact-editor/active-table-source/lld-first/release-ledger/full-fixed.py"
full = runpy.run_path(str(driver))
sha = check["package"]["sha"]


def suite(output):
    expected = json.loads((HERE/"result.json").read_text())["native"]["sha256"]
    with TemporaryDirectory(prefix="patchelf-prefix-stock-") as tmp:
        work = Path(tmp)
        baseline = work/"baseline"
        baseline.mkdir()
        prior = check["package"]["reference"](baseline)
        full["replay"].__globals__.update(SOURCE=check["SOURCE"], NATIVE=sha(prior))
        editor = check["extract"](work)
        patch = HERE/"direct.patch"
        check["call"](["patch","-s","-p1","-i",patch],editor)
        check["call"](["lake","build","patchelf"],editor)
        exe = editor/".lake/build/bin/patchelf"
        assert sha(exe) == expected
        packet = full["replay"](work, prior, check["SOURCE"]+"+"+sha(patch), exe)
        packet.update(patch_sha256=sha(patch),built_dynamic_sha256=sha(editor/"Editor/Dynamic.lean"),
                      suite_driver_sha256=sha(driver))
        full["store"](output,packet)


if __name__ == "__main__":
    suite(Path(sys.argv[1]))
