"""Run the actual moved executables against the registered i386 loader and package libraries."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

root = Path(sys.argv[1])
expected = json.loads((Path(__file__).parent / "controls.json").read_text())
loader = root / "guest/lib/ld-linux.so.2"
qemu = root / "guest/qemu"
package = root / "relocated/pkgs"
system = root / "runtime"
system.mkdir(exist_ok=True)
shutil.copyfile(root / "guest/lib/libc.so.6", system / "libc.so.6")
observed = []

for fixture in expected["cases"]:
    for role in ["original", "placed"]:
        binary = root / ("inputs" if role == "original" else "results") / (
            fixture if role == "original" else fixture + "-pair"
        )
        moved = package.parent / (fixture + "-" + role)
        shutil.copyfile(binary, moved)
        moved.chmod(0o755)
        for state in ["complete", "libfoo.so", "libbar.so"]:
            provider = package / state
            hidden = provider.with_suffix(".absent")
            if state != "complete":
                provider.rename(hidden)
            try:
                for eager in [False, True]:
                    env = {"PATH": os.defpath, "LC_ALL": "C"}
                    if eager:
                        env["LD_BIND_NOW"] = "1"
                    result = subprocess.run(
                        [qemu, loader, "--inhibit-cache", "--library-path",
                         str(package) + ":" + str(system), moved],
                        env=env, capture_output=True, timeout=15,
                    )
                    observed.append(dict(src=fixture, role=role, configuration=state,
                                         eager=eager, exit=result.returncode))
            finally:
                if state != "complete":
                    hidden.rename(provider)

assert observed == expected["guest"], observed
print(f"{len(observed)} moved guest outcomes match")
