"""Cold-check the two selected Versions modules and their success/trace implication."""
import io
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[4]
old = "392703b1941fe471ac03553830d08214620cf00a"
current = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
source = "editor/Editor/Versions.lean"
prior_blob = "77b8ac716e5d89b3838c67b457c5a95a2971db26"
current_blob = "036ff817b4e3c8f7ba2f39bb2e200a2bb299d090"

def git(*args):
    return subprocess.check_output(["git", "-C", repo, *args])

assert git("rev-parse", "dcf73c108:" + source).decode().strip() == prior_blob
for rev, blob, proof in [(old, prior_blob, "Authenticated"), (current, current_blob, "ProductionInclusion")]:
    assert git("rev-parse", rev + ":" + source).decode().strip() == blob
    with tempfile.TemporaryDirectory(prefix="patchelf-production-query-proof-") as tmp:
        root = Path(tmp)
        with tarfile.open(fileobj=io.BytesIO(git("archive",rev,"editor"))) as archive:
            archive.extractall(root, filter="data")
        subprocess.run(["lake","build","+Editor.Versions"], cwd=root/"editor", check=True)
        paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=root/"editor", text=True).strip()
        env = os.environ | {"LEAN_PATH":str(root)+":"+paths}
        original = git("show", old+":"+source).decode()
        (root/"Production.lean").write_text(original.replace("namespace Editor.Versions", "open Editor\nnamespace Production")
                                            .replace("end Editor.Versions","end Production"))
        if rev == old:
            (root/(proof+".lean")).write_text("""import Editor.Versions
import Production
theorem sameLayout : @Production.layout = @Editor.Versions.layout := rfl
theorem sameWordQuery : @Production.wordQuery = @Editor.Versions.wordQuery := rfl
#print axioms sameWordQuery
""")
        else:
            shutil.copyfile(here/(proof+".lean"),root/(proof+".lean"))
        for name in ["Production", proof]:
            subprocess.run(["lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],cwd=root,env=env,check=True)
        subprocess.run(["leanchecker","--fresh",proof],cwd=root,env=env,check=True)
        print(f"{proof} verified on {rev} with Versions blob {blob}",flush=True)
