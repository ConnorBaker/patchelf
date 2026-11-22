"""Bind the project imports that the compiler actually opened to their current module facets."""
from pathlib import Path
import gzip
import hashlib
import json
import os
import re
import shutil
import tempfile
from measure import closure

def original(ledger,root,sdk):
    modules=ledger["modules"]; allowed=closure(modules,["Patchelf.CLI.Flags"])
    assert hashlib.sha256((sdk/"lean").read_bytes()).hexdigest()==ledger["sdk"]["lean"]
    for n in modules:
        bindings=modules[n]["compilerBindings"]
        assert set(bindings)==closure(modules,[n])-{n},n
        for dep,entries in bindings.items():
            for path,expected in entries.items():
                segment=dep.replace(".","/")
                ext=path.rsplit(segment,1)[1]
                assert expected==modules[dep]["facets"][ext],(n,dep,path)
                assert dep in allowed

def observe(traceprefix,cwd,roots,mod,bindings):
    # One file per compiler thread so interrupted and resumed syscalls cannot interleave.
    read=set()
    pathpat=re.compile(r'openat\(AT_FDCWD, "([^"]+)", O_RDONLY[^)]*\)\s+=\s+[0-9]+')
    for t in traceprefix.parent.glob(traceprefix.name+".*"):
        for line in t.read_text().splitlines():
            hit=pathpat.search(line)
            if not hit:continue
            f=Path(hit[1]);f=f if f.is_absolute() else cwd/f
            for root in roots:
                if f.is_relative_to(root):
                    name=f.relative_to(root).as_posix()
                    if name.endswith((".olean",".olean.server",".olean.private",".ir")):
                        read.add((root,name))
                    break
        t.unlink()
    found={}
    for root,name in read:
        ext=next(ext for ext in [".olean.private",".olean.server",".olean",".ir"] if name.endswith(ext))
        n=name.removesuffix(ext).replace("/",".")
        # Equations and package facets are recorded at compilation, before this module can be replaced.
        if n==mod:continue
        h=hashlib.sha256((root/name).read_bytes()).hexdigest()
        assert h==bindings[n]["facets"][ext],(mod,n,ext)
        if n in found: assert ext not in found[n],(mod,n,ext)
        found.setdefault(n,{})[ext]=h
    expected=closure(bindings,[mod])-{mod}
    assert set(found)==expected,(mod,expected-set(found),set(found)-expected)
    assert all(".olean" in x for x in found.values())
    return {n:sorted(v) for n,v in sorted(found.items())}
