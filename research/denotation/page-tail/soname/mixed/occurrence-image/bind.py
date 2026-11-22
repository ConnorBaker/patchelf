"""Bind the two freshly built interfaces to the selected normal compiler graph."""
from pathlib import Path
import gzip, hashlib,json,os,subprocess,sys
repo,lower,ledger,lean,out=map(lambda p:Path(p).resolve(),sys.argv[1:])
sha=lambda b:hashlib.sha256(b).hexdigest()
normal=json.load(gzip.open(ledger))
product="2f449dc9674ff302c8e16ddf44355de095a77cab"
modules={}
for name,old in normal["modules"].items():
    f=lower/(name.replace(".","/")+".lean");b=f.read_bytes()
    if name.startswith("Patchelf"):
        assert b==subprocess.check_output(["git","-C",repo,"show",product+":lean/"+old["source"]])
    facets={ext:sha(f.with_suffix(ext).read_bytes()) for ext in old["facets"]}
    if name in ("Patchelf.CLI.Flags","Patchelf.Main"):
        deps=subprocess.check_output([lean,"--deps",f],cwd=lower,env={**os.environ,"LEAN_PATH":str(lower)}).decode().splitlines()
        deps=[d.removeprefix(str(lower)+"/").removesuffix(".olean").replace("/",".") for d in deps if d.startswith(str(lower)+"/")]
        assert sorted(deps)==sorted(old["direct"])
    else:
        assert facets==old["facets"] and sha(b)==old["sourceSHA"],name
    modules[name]=dict(source=sha(b),facets=facets,imports=old["direct"],physical=len(b.splitlines()),nonblank=sum(bool(s.strip()) for s in b.splitlines()))
record=dict(product=product,parent="75042a33b",donor=normal["source"],donorSHA=sha(ledger.read_bytes()),modules=modules)
out.write_bytes(gzip.compress(json.dumps(record,sort_keys=True).encode(),mtime=0))
print(len(modules),sum(v["physical"] for v in modules.values()),sum(v["nonblank"] for v in modules.values()),sum(len(v["imports"]) for v in modules.values()))
