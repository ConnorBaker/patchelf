"""Build the fixed-index laws and discriminate the ordinary first-spelling choice on the LLD package."""
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import tarfile
import tempfile

here = Path(__file__).resolve().parent
helpers = runpy.run_path(str(here.parent / "readers/replay.py"))
run, repo, sdk, revision = (helpers[k] for k in ("run", "REPO", "SDK", "SOURCE"))
editor, path = helpers["LEAN"], helpers["REQUEST"]
assert helpers["sha"](editor.read_bytes()) == "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"


def files(w, env, name):
    helpers["qualify"](w,name,0,["lean","--run",here.parent/"readers/Pool.lean"],env)
    src = w/name
    work = w/(name+"0")
    prepared, result = work/"prepared", work/"result"
    original = helpers["image"](src.read_bytes())
    _, _, _, sections = helpers["directory"](prepared.read_bytes())
    dynamic, = [s for _,s in sections if s[1] == 6]
    start = sections[dynamic[6]][1][4]
    data = bytearray(prepared.read_bytes())
    early = 2000
    text = path.encode()+b"\0"
    assert not any(data[start+early:start+early+len(text)])
    data[start+early:start+early+len(text)] = text
    duplicate, changed = work/"duplicate",work/"changed"
    duplicate.write_bytes(data)
    answers = []
    for flags in ([],["--print-rpath"]):
        proc = run(editor,*flags,"--set-rpath",path,"--output",changed,duplicate)
        assert proc.stdout == (b"\n" if flags else b"") and not proc.stderr
        answers.append(changed.read_bytes())
    assert answers[0] == answers[1]
    changed.chmod(0o755)
    live = helpers["FIXED"] | {"LD_PRELOAD":f"{w/'live.so'}:{w/'arrays.so'}",
            "ORIGINAL_DEBUG_SLOT":str(original[2]),"ORIGINAL_INIT_SLOT":str(original[0][25]),
            "ORIGINAL_FINI_SLOT":str(original[0][26])}
    receipt = {}
    for kind, inp, out in (("exact",prepared,result),("duplicate",duplicate,changed)):
        observation = helpers["observe"](out,original,live)
        assert (observation["fixed_init"] == observation["active_init"]) == (kind=="exact")
        row = run("lean","--run",w/"Consumer.lean",src,inp,out,path,kind,cwd=w,env=env)
        assert run(editor,"--print-rpath",out).stdout == path.encode()+b"\n"
        receipt[kind] = {"source":helpers["sha"](src.read_bytes()),"output":helpers["sha"](out.read_bytes()),
            "original_word_elected_index_pool_size":row.stdout.decode().strip(),
            "observations":observation}
    # A subscriber to the low byte imposes a different condition on the same original.
    initial_word = receipt["exact"]["observations"]["active_init"]
    residue = initial_word % 256
    begin = len(original[1])
    first = begin + (residue-begin) % 256
    assert first < initial_word and first % 256 == residue
    partial = helpers["qualify"](w,name,first-initial_word,["lean","--run",here.parent/"readers/Pool.lean"],env)
    read = partial["final_readings"]
    assert read["same_init"] == 0 and read["fixed_init"] % 256 == read["active_init"] % 256
    receipt["low_byte"] = {"index":first,"pool_size":partial["pool_size"],"output":partial["output_sha256"],
                           "output_size":partial["size"],"observations":read}
    return receipt


def verify(w):
    env = os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"]}
    archive = run("git","-C",repo,"archive",revision,"editor").stdout
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(w,filter="data")
    proofs = w/"editor/proofs"
    dep = proofs/".lake/packages/batteries"
    dep.parent.mkdir(parents=True)
    run("git","clone","-q","--shared",repo/"editor/proofs/.lake/packages/batteries",dep)
    pin = json.loads((proofs/"lake-manifest.json").read_text())["packages"][0]["rev"]
    run("git","-C",dep,"checkout","-q","--detach",pin)
    run("lake","build","+Editor.Dynamic","+Batteries.Tactic.OpenPrivate",cwd=proofs,env=env)
    env["LEAN_PATH"] = str(w)+":"+run("lake","env","printenv","LEAN_PATH",cwd=proofs,env=env).stdout.decode().strip()
    for mod in ("LockedIndex","FileBound","LowByte","Consumer"):
        shutil.copyfile(here/(mod+".lean"),w/(mod+".lean"))
        run("lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean",cwd=w,env=env)
    (w/"Checked.lean").write_text("import Consumer\nimport FileBound\nimport LowByte\n#print axioms LockedIndex.lowByteBudget\n#print axioms LockedIndex.budget\n#print axioms LockedIndex.namedBound\n")
    run("lean","-DwarningAsError=true","-o","Checked.olean","Checked.lean",cwd=w,env=env)
    run("leanchecker","--fresh","Checked",cwd=w,env=env)
    helpers["sources"](w)
    assert helpers["sha"]((w/"vexe-lld").read_bytes()) == "a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    return {name:files(w,env,name) for name in ("vexe-lld","vexe")}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-index-law-") as tmp:
        print(json.dumps(verify(Path(tmp)),indent=2,sort_keys=True))
