"""Observe the exact corrected product interfaces on all four frozen input files."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

from replay import HERE, N, sha

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("sdk",type=Path)
p.add_argument("product",type=Path,help="successful normal product Git checkout")
p.add_argument("--report",type=Path)
a=p.parse_args()
product=a.product.resolve()
src=product/"lean"
lib=src/".lake/build/lib/lean"
env={"PATH":str(a.sdk)+":"+os.defpath,"LC_ALL":"C",
     "LEAN_PATH":f"{lib}:{src}/.lake/packages/Cli/.lake/build/lib/lean"}
revision=subprocess.check_output(["git","-C",product,"rev-parse","HEAD"],text=True).strip()
assert revision.startswith("86f63c64f")
bindings={n:{"source":sha(src/(n+".lean")),"interface":sha(lib/(n+".olean"))} for n in
          ["Patchelf/Elf/ClassObjects","Patchelf/Elf/MappedPathSet","Patchelf/Elf/PathSymbolNames"]}
result={"product":revision,"sdk":subprocess.check_output([a.sdk/"lean","--version"],text=True).strip(),
        "bindings":bindings,"probe":sha(HERE/"ProductProbe.lean"),"cases":{}}
guide=json.loads((HERE/"matched.json").read_text())
with tempfile.TemporaryDirectory(prefix="product-zarray-") as ds, tarfile.open(HERE/"fixture-inputs.tar.gz","r:gz") as archive:
    for name in ["linked","spare","split","file-prefix"]:
        path=Path(ds)/(name+".so")
        path.write_bytes(archive.extractfile(path.name).read())
        assert sha(path)==guide["cases"][name]["sha"]
        rows=subprocess.check_output([a.sdk/"lean","--run",HERE/"ProductProbe.lean",path,str(guide["geometry"]["address"]),str(N)],
                                     text=True,env=env,timeout=30).splitlines()
        expected=name!="file-prefix"
        assert len(rows)==11 and all(("zeroFillCovers=true" in r)==expected for r in rows[:-1]),rows
        assert all(("objectPayload ok: 2097152 zero=true" in r)==expected for r in rows[:-1]),rows
        assert rows[-1]==("initialObjects ok" if expected else "initialObjects error: unsupported i386 runtime extent")
        result["cases"][name]={"sha":sha(path),"lines":rows}
if a.report:
    a.report.write_text(json.dumps(result,indent=2)+"\n")
print("PASS exact product readers on four files, ten independently acquired role contexts per file")
