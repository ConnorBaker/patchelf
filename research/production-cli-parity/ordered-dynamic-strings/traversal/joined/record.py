"""Hash the actual proof leaves and imported product modules at one frozen cut."""
import argparse,hashlib,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ("repo","leaves","fixtures"):p.add_argument("--"+k,type=Path,required=True)
p.add_argument("--commit",default="313be1f31aa5cbd9b889585994e48b54673d4660")
a=p.parse_args(); commit=a.commit
assert subprocess.check_output(["git","-C",a.repo,"rev-parse","HEAD"],text=True).strip()==commit
lean=a.repo/"lean";lib=lean/".lake/build/lib/lean";ir=lean/".lake/build/ir"
sha=lambda b:hashlib.sha256(b).hexdigest()
root="Patchelf.Elf.ClassPathSlot"
def stem(name):return Path(*name.split("."))
setup=lambda name:json.loads((ir/stem(name).with_suffix(".setup.json")).read_text())
product={}; bindings=0
for n in sorted({root,*[n for n in setup(root)["importArts"] if n.startswith("Patchelf.")]}):
 s=stem(n);src=lean/s.with_suffix(".lean");raw=src.read_bytes()
 assert raw==subprocess.check_output(["git","-C",str(a.repo),"show",commit+":lean/"+str(s.with_suffix(".lean"))])
 actual=lib/s.with_suffix(".olean")
 product[n]=[sha(raw),sha(actual.read_bytes())]
 for imported,arts in setup(n)["importArts"].items():
  if imported.startswith("Patchelf."):
   o=next(Path(x) for x in arts if x.endswith(".olean"));active=lib/stem(imported).with_suffix(".olean")
   assert sha(o.read_bytes())==sha(active.read_bytes()); bindings+=1
fresh={n:[sha((a.leaves/(n+".lean")).read_bytes()),sha((a.leaves/(n+".olean")).read_bytes())] for n in ["PathEffect","FreshCommon","RowLaws","Original","FreshObservation","Public","Audit"]}
witness={name:sha((a.fixtures/name/"source").read_bytes()) for name in ["apt-stored-libc.so.6","bluetooth-stored-bc.so.6","bluetooth-stored-libc.so.6"]}
print(json.dumps({"source":commit,"productionSourceAndOlean":product,"productTableBindingsChecked":bindings,"externalSourceAndOlean":fresh,"witnessSource":sha((a.leaves/"SourceWitness.lean").read_bytes()),"witnessInputs":witness},indent=2))
