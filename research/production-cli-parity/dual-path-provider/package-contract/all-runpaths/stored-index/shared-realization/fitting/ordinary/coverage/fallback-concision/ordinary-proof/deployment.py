"""Check the generated all-effects theorem's right-hand action against f2c1d1e99 itself."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import re
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for f in ["sdk","product","report"]: p.add_argument("--"+f,type=Path,required=True)
    a=p.parse_args()
    sdk,product=a.sdk.resolve(),a.product.resolve()
    native=json.loads(gzip.decompress((HERE.parent/"normal-native/main.json.gz").read_bytes()))
    comparison=json.loads((HERE.parent/"receipt.json").read_bytes())
    build=runpy.run_path(str(HERE.parent/"replay.py"))
    old=build["git"](product,"779d9fe0b","lean/Patchelf/CLI/Flags.lean").decode()
    installed=build["git"](product,"f2c1d1e99","lean/Patchelf/CLI/Flags.lean")
    assert installed==(product/"Patchelf/CLI/Flags.lean").read_bytes()
    source=hashlib.sha256(installed).hexdigest()
    flags=native["modules"]["Patchelf.CLI.Flags"]
    assert source==flags["sourceSHA"]==comparison["flagsSHA"]
    inputs=build["sections"](old,installed.decode())
    inputs["Deployment"]=(HERE/"Deployment.lean").read_text()
    receipt={}
    with tempfile.TemporaryDirectory(prefix="ordinary-deployment-") as tmp:
        root=Path(tmp)
        lower=product/".lake/build/lib/lean"
        for ext,dig in flags["facets"].items():
            assert hashlib.sha256((lower/"Patchelf/CLI/Flags").with_suffix(ext).read_bytes()).hexdigest()==dig
        env=os.environ|{"LEAN_PATH":os.pathsep.join(map(str,[root,product/".lake/packages/Cli/.lake/build/lib/lean",lower])),
                         "PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
        for n in ["Compare","Proposed","Deployment"]:
            text=inputs[n].encode()
            assert n=="Deployment" or hashlib.sha256(text).hexdigest()==comparison["modules"][n]["sourceSHA"],n
            f=root/(n+".lean"); f.write_bytes(text)
            cmd=[sdk/"lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f]
            r=subprocess.run(cmd,cwd=root,env=env,capture_output=True,text=True)
            print(r.stdout,r.stderr,flush=True)
            assert r.returncode==0,n
            receipt[n]={"physical":len(text.splitlines()),"source":hashlib.sha256(text).hexdigest(),
                        "olean":hashlib.sha256(f.with_suffix(".olean").read_bytes()).hexdigest(),"audit":r.stdout.strip()}
        audit=root/"Audit.lean"
        audit.write_text("import Deployment\n#print axioms Patchelf.CLI.FallbackComparison.deployed\n")
        receipt["Deployment"]["audit"]=subprocess.check_output([sdk/"lean","-DwarningAsError=true",audit],
                    cwd=root,env=env,text=True).strip()
        ax=receipt["Deployment"]["audit"]
        print(ax,flush=True)
        m=re.search(r"depends on axioms: \[(.*)\]$",ax)
        assert ax.endswith("does not depend on any axioms") or (m and set(m[1].split(", ")) <=
                    {"propext","Quot.sound","Classical.choice"}),ax
        subprocess.run([sdk/"leanchecker","--fresh","Deployment"],cwd=root,env=env,check=True)
    assert "sorryAx" not in receipt["Deployment"]["audit"]
    a.report.write_text(json.dumps({"candidate":native["source"],"flagsSource":source,"flagsFacets":flags["facets"],
                        "modules":receipt,"kernel":"leanchecker --fresh Deployment succeeded"},indent=2)+"\n")
if __name__=="__main__":
    main()
