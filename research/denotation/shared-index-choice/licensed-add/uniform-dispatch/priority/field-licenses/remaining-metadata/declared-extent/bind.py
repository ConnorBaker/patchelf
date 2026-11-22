"""Record source, interface and actual project imports of the two VM configurations."""
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

def node(sdk,prefixes,name):
    path=Path(name.replace(".","/"))
    base=next(p for p in prefixes if (p/path.with_suffix(".olean")).is_file())
    src=base/path.with_suffix(".lean")
    env={"PATH":str(sdk)+":"+os.environ["PATH"],"LEAN_PATH":":".join(map(str,prefixes))}
    r=subprocess.check_output([sdk/"lean","--deps",src],env=env,text=True)
    imports=set()
    for filename in r.splitlines():
        f=Path(filename)
        for p in sorted(prefixes,key=lambda x:len(x.parts),reverse=True):
            if f.is_relative_to(p):
                dep=str(f.relative_to(p).with_suffix("")).replace("/",".")
                imports.add(dep)
                break
    sha=lambda b:hashlib.sha256(b).hexdigest()
    return dict(source=sha(src.read_bytes()),lines=len(src.read_bytes().splitlines()),imports=sorted(imports),
                facets={ext:sha((base/path.with_suffix(ext)).read_bytes()) for ext in (".olean",".olean.private",".olean.server",".ir") if (base/path.with_suffix(ext)).exists()})

def observe(sdk,base,trial,role,wire):
    allnames={str(f.relative_to(base).with_suffix("")).replace("/",".") for f in base.rglob("*.lean")}
    def graph(prefix,names):
        with concurrent.futures.ThreadPoolExecutor(8) as pool:
            return dict(zip(names,pool.map(lambda n:node(sdk,prefix,n),names)))
    selected=graph([role,base],sorted(allnames|{"Extent","PathCapacity","PathPoolAdmission"}))
    rev={"Patchelf.Elf.Validate"}
    while True:
        nxt=rev|{n for n in allnames if rev.intersection(selected[n]["imports"])}
        if nxt==rev:break
        rev=nxt
    changed=graph([wire,trial],sorted(rev|{"WireExtent","AppendExtent","Extent","PathCapacity","PathPoolAdmission"}))
    alt=selected|changed
    def cost(g,roots):
        got=set()
        def visit(n):
            if n in got:return
            got.add(n)
            for dep in g[n]["imports"]:visit(dep)
        for r in roots:visit(r)
        return [len(got),sum(g[n]["lines"] for n in got),sum(len(g[n]["imports"]) for n in got)]
    return {"product":"2038804beea91f6c1f9e1d9e646a4bfb59250396","selected":selected,"changed":changed,
            "roots":{"selected.Main":cost(selected,["Patchelf.Main"]),"trial.Main":cost(alt,["Patchelf.Main"]),
                     "selected.Main+pathPool":cost(selected,["Patchelf.Main","PathCapacity"]),
                     "trial.Main+checkedAppend":cost(alt,["Patchelf.Main","AppendExtent"]),
                     "trial.Main+both":cost(alt,["Patchelf.Main","AppendExtent","PathCapacity"])}}
