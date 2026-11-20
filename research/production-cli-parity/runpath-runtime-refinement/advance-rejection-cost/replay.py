"""Run in a new directory against the registered cac75 source dependencies."""
import argparse, ctypes, hashlib, json, os, platform, re, shutil, statistics, subprocess
from pathlib import Path

p = argparse.ArgumentParser()
for arg in ("lean","imports","work"):
    p.add_argument("--"+arg,type=Path,required=True)
a = p.parse_args()
home = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git","-C",home,"rev-parse","--show-toplevel"],text=True).strip())
work = a.work.resolve()
lean,imports = a.lean.resolve(),a.imports.resolve()
work.mkdir(parents=True,exist_ok=False)
env=dict(os.environ,LEAN_PATH=str(work)+os.pathsep+str(imports))
run=lambda args: subprocess.check_output(args,cwd=work,env=env,text=True).strip()
sha=lambda data: hashlib.sha256(data).hexdigest()
for name in ("Before.lean","Bench.lean","Old.lean","Facts.lean","source.s","align.py"):
    shutil.copyfile(home/name,work/name)
after=subprocess.check_output(["git","-C",repo,"show","cac75cb5:lean/Patchelf/Elf/PathDynamicAdvance.lean"])
(work/"After.lean").write_bytes(after)
baseline=json.loads((home/"receipt.json").read_text())
assert sha(after)==baseline["sources"]["selected"]
assert sha((work/"Before.lean").read_bytes())==baseline["sources"]["legacy"]
for name in ("Before","After"):
    run([lean,"-DwarningAsError=true","-o",name+".olean",name+".lean"])
run(["as","source.s","-o","source.o"])
run(["ld","-shared","--hash-style=both","--spare-dynamic-tags=72","--section-start",".dynamic=0x30000",
     "-soname","libadvance.so","-rpath","$ORIGIN/lib","source.o","-o","base.so"])
run(["python3","align.py"])
assert platform.machine()=="aarch64"
assert ctypes.CDLL(str(work/"many.so")).check_provider()==42
fixture=sha((work/"many.so").read_bytes())
assert fixture==baseline["input_sha256"], fixture
assert run([lean,"--run","Facts.lean","many.so"])==baseline["eligibility"]
sources={"factored":"Bench.lean","prior":"Old.lean"}
for src in sources.values():
    assert run([lean,"--run",src,"base.so"]).startswith("ok 132344 elapsedNs=")
samples={name:[] for name in sources}
for i in range(5):
    for name in (reversed(sources) if i%2 else sources):
        text=run([lean,"--run",sources[name],"many.so"])
        match=re.fullmatch(re.escape(baseline["refused"])+r" elapsedNs=(\d+)",text)
        assert match,text
        samples[name].append(int(match[1]))
print(json.dumps(dict(input_sha256=fixture,samples_ns=samples,
                      median_ns={n:statistics.median(v) for n,v in samples.items()}),indent=2))
