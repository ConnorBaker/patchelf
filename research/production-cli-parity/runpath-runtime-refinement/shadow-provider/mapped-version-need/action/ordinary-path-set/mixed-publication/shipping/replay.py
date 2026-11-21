"""Rebuild the research consumer over a source/facet-bound 12b5 ordinary library."""
import argparse, gzip, hashlib, io, json, os, subprocess, tarfile, tempfile
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for k in ["repo","sdk","tier","source","output"]:
    p.add_argument("--" + k, type=Path, required=True)
a = p.parse_args()
here = Path(__file__).resolve().parent
base = a.tier.resolve()
sdk = a.sdk.resolve()
repo = a.repo.resolve()
source, output = a.source.resolve(), a.output.resolve()
rows = json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
area = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/"
pin = "6c3f1b307dd8f1fb9b31a75e07955da25cd1fc8d"
def blob(path):
    return subprocess.check_output(["git","-C",repo,"show",pin+":"+area+path])
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
historical = "production/mapped-objects/qualified/projected-pools/one-key/publication/protected-writes/complete-one-key/sources.tar.gz"
with tempfile.TemporaryDirectory(prefix="mixed-shipping-") as tmp:
    d = Path(tmp).resolve()
    env = dict(os.environ, LEAN_PATH=str(d), PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    with tarfile.open(fileobj=io.BytesIO(blob(historical))) as kit:
        for name in ["PriorityMeaning","PrioritySelection","NoteMemoryView"]:
            (d/(name+".lean")).write_bytes(kit.extractfile(name+".lean").read())
    (d/"PathPhase.lean").write_bytes(blob("action/ordinary-path-set/mixed-publication/source/PathPhase.lean"))
    (d/"FactorAction.lean").write_bytes(blob("action/object-projection/FactorAction.lean").replace(
        b"simp [Source.meaning,applyRename", b"simp [Source.meaning,rolesMeaning,applyRename"))
    for f in here.glob("*.lean"):
        (d/f.name).write_bytes(f.read_bytes())
    seen = set()
    def bind(name):
        if name in seen: return
        seen.add(name)
        row = rows[name]
        for k in row["deps"]: bind(k)
        f = Path(name.replace(".","/")+".lean")
        if not (d/f).exists():
            assert sha(base/f) == row["source"] and sha((base/f).with_suffix(".olean")) == row["artifact"], name
            (d/f).parent.mkdir(parents=True,exist_ok=True)
            for file in (base/f).parent.glob(f.stem+".*"):
                if file.is_file(): (d/f.with_name(file.name)).symlink_to(file.resolve())
        else:
            assert sha(d/f) == row["source"], name
            subprocess.run([sdk/"lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f],cwd=d,env=env,check=True)
        deps = subprocess.check_output([sdk/"lean","--deps",f],cwd=d,env=env,text=True).splitlines()
        resolved = {str(Path(x).relative_to(d))[:-6].replace("/",".") for x in deps if Path(x).is_relative_to(d)}
        assert resolved == set(row["deps"]), (name,resolved,set(row["deps"]))
    bind("Publication")
    subprocess.run([sdk/"leanchecker","Publication"],cwd=d,env=env,check=True)
    result = subprocess.check_output([sdk/"lean","-DwarningAsError=true","--run","ShippingCases.lean",source,output],cwd=d,env=env,text=True)
    assert result == (here/"control.log").read_text(), result
    print(result,end="")
