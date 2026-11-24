"""Withdraw each actual original-window guard separately and require its proof obligation to fail."""
from pathlib import Path
import os
import shutil
import subprocess


def guard_controls(work, editor, candidate):
    directories = [editor/".lake/build/lib/lean", editor/"proofs/.lake/build/lib/lean",
                   editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]
    module = Path("Editor/ResolutionNote.lean")
    source = (editor/module).read_text()
    results = {}
    for label, expression in [
        ("placement", "Header.preserves src spans plan"),
        ("metadata", "Header.preserves staged (Header.fileReaders after support.ranges ++ spans) ws"),
    ]:
        folder = work/label
        (folder/"Editor").mkdir(parents=True)
        for original in (directories[0]/"Editor").iterdir():
            if not original.name.startswith("ResolutionNote."):
                (folder/"Editor"/original.name).symlink_to(original)
        old = f"unless {expression} do"
        assert source.count(old) == 1
        (folder/module).write_text(source.replace(old, "unless true do"))
        shutil.copyfile(candidate, folder/"KeptWindows.lean")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [folder, *directories])))
        flags = ["lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
        subprocess.run([*flags, "-o", module.with_suffix(".olean"), module], cwd=folder, env=env, check=True)
        check = subprocess.run([*flags, "KeptWindows.lean"], cwd=folder, env=env,
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        failures = [line for line in check.stdout.splitlines() if ": error:" in line]
        missing = "⊢ preserves src" if label == "placement" else "⊢ preserves staged"
        if (check.returncode != 1 or not failures or "assumption" not in failures[0] or
                missing not in check.stdout or any("simp" not in error for error in failures[1:])):
            raise ValueError(check.stdout)
        results[label] = failures[0]
    return results
