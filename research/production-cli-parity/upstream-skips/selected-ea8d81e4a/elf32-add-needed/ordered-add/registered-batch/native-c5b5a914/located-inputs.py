from pathlib import Path
import subprocess as sp,sys,tarfile,io,types,json,hashlib
r,d=map(Path,sys.argv[1:]);p="research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need"
def blob(ref,path):return sp.check_output(["git","-C",r,"show",ref+":"+path])
a=blob("7cbfc816fe0e4441d53f39149a01c780f62cddaf",p+"/independent/versym-inputs.tar.gz")
(d/"pkg").mkdir();t=tarfile.open(fileobj=io.BytesIO(a),mode="r:gz")
for name in ["one","old.so","both.so"]:
 m=next(m for m in t.getmembers() if Path(m.name).name==name);(d/"pkg"/name).write_bytes(t.extractfile(m).read())
p+="/action/ordinary-path-set/mixed-publication/shipping/source-total/located-provider"
m=types.ModuleType("fixtures");exec(blob("2e6c48d26278d75c5272da7e82313de60a083de6",p+"/fixtures.py"),m.__dict__)
(d/"located").mkdir();m.originals((d/"pkg/one").read_bytes(),d/"located")
(d/"vm-outputs.json").write_bytes(blob("2e6c48d26278d75c5272da7e82313de60a083de6",p+"/outputs.json"))
