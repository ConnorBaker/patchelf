"""Compare the audited environments using the kernel terms of both source closures."""
import os
import shutil
import subprocess
from pathlib import Path

def type_link(sdk, work):
    packet = Path(__file__).resolve().parent
    final = work / "67eb"
    old = work / "aecca"
    env = dict(os.environ, PATH=str(sdk / "bin") + ":" + os.environ["PATH"])
    original_source = (old / "Patchelf/Elf/ClassPlacement.lean").read_text()
    original_action = original_source.split("def setPathRefs (", 1)[1].split("\n\n", 1)[0]
    adapter = (packet / "Adapters.lean").read_text()
    if "def oldPathAction (" + original_action + "\n" not in adapter:
        raise ValueError("The original ByteArray implementation differs from its typed adapter")
    shutil.copyfile(packet / "Adapters.lean", final / "Adapters.lean")
    bound = dict(env, LEAN_PATH=str(final))
    subprocess.run(["lean", "-DwarningAsError=true", "-o", "Adapters.olean", "Adapters.lean"],
                   cwd=final, env=bound, check=True)
    subprocess.run(["leanchecker", "Adapters"], cwd=final, env=bound, check=True)
    env.pop("LEAN_PATH", None)
    result = subprocess.check_output(["lean", "--run", packet / "TermLink.lean", old, final],
                                     cwd=work, env=env)
    (work / "typed.log").write_bytes(result)
    if result != (packet / "typed.log").read_bytes():
        raise ValueError("The historical/public reachable kernel-term comparison changed")
