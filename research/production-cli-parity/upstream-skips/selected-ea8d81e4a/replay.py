"""Replay the exact upstream relative-debugger case on its saved MIPS input."""
from pathlib import Path
import gzip
import hashlib
import subprocess
import sys
import tempfile

repo, native = (Path(p).resolve() for p in sys.argv[1:])
def digest(data):
    return hashlib.sha256(data).hexdigest()

assert hashlib.file_digest(native.open("rb"), "sha256").hexdigest() == "c08a20f024939600f0176b6515faeb9d8196accbcf79f8bd39c83c9d47082d5c"
script = subprocess.check_output(["git", "-C", str(repo), "show", "2b4b49d3:tests/remove-rld-map-rel.sh"])
assert digest(script) == "18cf54ab209d719c24218edcc049b3675cdaafec9ae1a8ea3588a5652ebed005"
source = gzip.decompress(subprocess.check_output([
    "git", "-C", str(repo), "show", "471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz"]))
assert digest(source) == "bb7ea45aaaaead8a69531f520a0d2dec7ba3cb039af94a4405ed8de2a1b72e3e"
with tempfile.TemporaryDirectory(prefix="patchelf-upstream-mips-removal-") as temp:
    root = Path(temp)
    (root / "src").mkdir()
    (root / "tests").mkdir()
    (root / "src/patchelf").symlink_to(native)
    tests = root / "tests"
    (tests / "main").write_bytes(source)
    (tests / "remove-rld-map-rel.sh").write_bytes(script)
    subprocess.run(["sh", "-ex", "./remove-rld-map-rel.sh"], cwd=tests, check=True)
    assert (tests / "main").read_bytes() == source
    for name, expected in [
        ("needed", "d4010a203e6f35bbf1cae8e542a2262c04f2d134ed2c1049c9365cd04fe035f2"),
        ("rpath", "a3cedd1ef862d2eae306f0bb8ba162e8f1b490e6204d34def2dc7006c748b8a5")]:
        assert digest((tests / "scratch/remove-rld-map-rel" / name).read_bytes()) == expected
print("PASS: exact upstream MIPS relative-debugger removal case; historical official counts unchanged")
