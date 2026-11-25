"""Re-elaborate the path and numeric-law modules against the replacement's Main."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from build import ROOT, JOINT, v


def check(native, graph):
    graph.mkdir()
    editor = native.parents[3]
    batteries = ROOT / "editor/proofs/.lake/packages/batteries"
    revision = subprocess.check_output(["git","rev-parse","HEAD"],cwd=batteries,text=True).strip()
    assert revision == "4af7237d146261353907b06a01b6f3fc06cfa067"
    sdk = v["h"]["SDK"]
    env = os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"],
                        "LEAN_PATH":os.pathsep.join(map(str,[graph, native.parents[1] / "lib/lean",
                            batteries / ".lake/build/lib/lean"]))}
    result = {}
    for source in [editor/"proofs/OneInput.lean",editor/"proofs/FirstPath.lean",JOINT.parent/"contract/Retained.lean"]:
        shutil.copyfile(source,graph/source.name)
        cmd = ["lean","-DwarningAsError=true","-DmaxHeartbeats=1500000","-o",source.stem+".olean",source.name]
        subprocess.run(cmd,cwd=graph,env=env,check=True)
        result[source.name] = hashlib.sha256(source.read_bytes()).hexdigest()
    retained = (graph/"Retained.lean").read_text()
    proof,driver,_ = retained.partition("\ndef main (args : List String) : IO Unit :=")
    assert driver and proof.rstrip().endswith("end FirstPathContract")
    (graph/"RetainedContract.lean").write_text(proof)
    subprocess.run(["lean","-DwarningAsError=true","-o","RetainedContract.olean","RetainedContract.lean"],
                   cwd=graph,env=env,check=True)
    result["RetainedContract.lean"] = hashlib.sha256(proof.encode()).hexdigest()
    module = "ReplacementLaws"
    (graph/(module+".lean")).write_text("import FirstPath\nimport RetainedContract\n")
    subprocess.run(["lean","-DwarningAsError=true","-o",module+".olean",module+".lean"],cwd=graph,env=env,check=True)
    subprocess.run(["leanchecker","--fresh",module],cwd=graph,env=env,check=True,stdout=sys.stderr)
    return {"native":v["sha"](native),"fresh_root":module,"source_modules":result,"batteries":revision}


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-callback-path-laws-") as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(work)/"proofs"),indent=2))
