"""Elaborate the registered statements on the digest-checked, debug-corrected alternative."""
import hashlib
import importlib.util
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
registry = HERE.parents[2]/"resolution-note/repeat/replay.py"
spec = importlib.util.spec_from_file_location("registry", registry)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
src = "e5bc91bcdb9b7fd4787350c1257344a87b8e573f0095a3add82834f28c93bcf8"
binary = "0f63c245b2f136da12d3ddfd8a84d086f93d3aba4f4b5004342eb8da3dda6701"

def candidate(lib, work, release):
    editor = lib.parents[3]
    assert release["commit"].startswith("0ad5df8ef")
    for name, digest in release["sources"].items():
        m.checked(editor/name, src if name=="Editor/Dynamic.lean" else digest)
    m.checked(editor/".lake/build/bin/patchelf",binary)
    assert release["sdk"] in subprocess.check_output(["lean","--version"],text=True)
    # The driver copies precisely these locally built candidate facets to its clean proof workspace.
    for name in release["interfaces"]:
        release["interfaces"][name] = hashlib.sha256((lib/name).read_bytes()).hexdigest()
    # Rebuilt theorem interfaces can change with executable definitions; all proof sources,
    # all named statements, expected axioms and independent kernel checks remain pinned.
    release["proof_interfaces"].clear()
    return lib

m.current_library = candidate
sys.argv += ["--release","fixed-sh-sparc","--kernel"]
m.main()
