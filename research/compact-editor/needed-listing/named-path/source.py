"""Exercise the named-owner source constructor and the same ordinary file calls."""
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
publication = here.parents[1] / "shared-path-inventory/fitting-private/acquisition/publication"
source = runpy.run_path(str(publication / "source-case/general/replay.py"))["source"]
work, editor = map(lambda p: Path(p).resolve(), sys.argv[1:3])
env = dict(os.environ)
tool = editor / ".lake/build/bin/patchelf"
probe = lambda original, text, proposed: source.probe(work, env, original, text, proposed)

with TemporaryDirectory(prefix="patchelf-named-source-") as tmp:
    package = Path(tmp)
    source.pkg.providers(package)
    original, predicted, actual = (package / f for f in ["original.so", "proposed.so", "actual.so"])
    source.pkg.build(package, original, 0, False, True)
    _, address, _, _ = source.pkg.facts(original.read_bytes())
    source.pkg.build(package, original, address, False, True)
    assert source.pkg.guest(original) == (17, 36)
    assert probe(original, "$ORIGIN/new", predicted) == "qualified"
    subprocess.run([tool, "--set-rpath", "$ORIGIN/new", "--output", actual, original], check=True)
    assert actual.read_bytes() == predicted.read_bytes() and source.pkg.guest(actual) == (29,36)
    print("ordinary qualified, computed file equals printed/loader RUNPATH update")
    mutant = package / "different-name.so"
    data = bytearray(original.read_bytes())
    assert data.count(b".dynamic\0") == 1
    mutant.write_bytes(data.replace(b".dynamic\0", b".xynamic\0"))
    assert source.pkg.guest(mutant) == (17, 36)
    rejection = probe(mutant, "$ORIGIN/new", predicted)
    assert rejection != "qualified" and ".dynamic" in rejection
    for flags in [[], ["--print-rpath"]]:
        actual.write_bytes(b"sentinel")
        result = subprocess.run([tool,*flags,"--set-rpath","$ORIGIN/new","--output",actual,mutant],capture_output=True)
        assert result.returncode == 1 and not result.stdout and b"cannot find section '.dynamic'" in result.stderr
        assert actual.read_bytes() == b"sentinel"
    print("renamed source still executes, qualifier and both public commands reject before publication")

case = runpy.run_path(str(publication/"source-case/general/origin/case.py"))["check"]
case(work, editor, env, source.pkg, probe)
