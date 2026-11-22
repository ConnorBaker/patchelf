"""Check the WP and direct range rules over the same actual ELF reader sources."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SIBLING = HERE.parent.parent / "record-backed-roles"
PIN = "8d616f014b1e0b209657e70499a433afed94cf9a"
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def run(sdk, supplied, stage):
    sdk = sdk.resolve()
    repo = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    graph = json.loads((HERE/"lower.json").read_text())
    lower = supplied or stage/"lower"
    env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,[stage, lower])), "PATH":str(sdk)+":"+os.environ["PATH"]}
    def call(*args, cwd=stage):
        return subprocess.run(args, cwd=cwd, env=env, check=True, text=True, stdout=subprocess.PIPE).stdout
    assert "4.29.1" in call(sdk/"lean","--version")
    def strict(*args, cwd=stage):
        return call(sdk/"lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", *args,cwd=cwd)
    done=set()
    def verify(n):
        if n in done:return
        row=graph[n]
        for other in row["direct"]:verify(other)
        rel=Path(n.replace(".","/")+".lean"); f=lower/rel
        if not supplied:
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(subprocess.check_output(["git","-C",repo,"show",PIN+":lean/"+str(rel)]))
            strict("-o",rel.with_suffix(".olean"),rel,cwd=lower)
        assert digest(f)==row["source"],n
        if supplied:
            for ext,h in row["facets"].items(): assert digest(f.with_suffix(ext))==h,(n,ext)
        done.add(n)
    verify("Patchelf.Elf.SourceInsertion.RowDecoder")
    dense=(lower/"Patchelf/Elf/SourceInsertion/RowDecoder.lean").read_text()
    split=(SIBLING/"RecordScan.lean").read_text()
    assert hashlib.sha256(split.encode()).hexdigest()=="7d8cd34ee752d9b31c1c27906603477bd3378a72f4cfc53d6463707a0b7a310c"
    dense=dense[dense.index("theorem decode_rows"):dense.index("end Patchelf")]
    split=split[split.index("theorem scanRows"):split.index("end StoredMapped")]
    old="scanUntil _ _ room states done loop next last"
    results={}
    for helper, client in [("RangeWP","Cases"),("Direct","DirectCases")]:
        shutil.copy(HERE/(helper+".lean"),stage)
        new=f"{helper}.through _ _ room states (.ok done) loop next last"
        body="import Patchelf.Elf.ClassPlacement\nimport "+helper+"\nopen Patchelf Elf ClassView\nnamespace "+helper+"\n"
        body+=dense.replace(old,new)+split.replace("CompactProof."+old,new)+(HERE/"ReadFailure.txt").read_text().replace("RangeWP.through",helper+".through")+"end "+helper+"\n"
        (stage/(client+".lean")).write_text(body)
        for n in [helper,client]:
            strict("-o",n+".olean",n+".lean")
        call(sdk/"leanchecker","--fresh",client)
        declarations=["through","decode_rows","scanRows","failedRead"]
        audit=f"import {client}\n"+''.join(f"#print axioms {helper}.{n}\n" for n in declarations)
        (stage/"Audit.lean").write_text(audit)
        reports=strict("Audit.lean").strip().splitlines()
        assert len(reports)==4,reports
        for line in reports:
            if "depends on axioms: [" in line:
                assert set(line.split("[",1)[1].rstrip("]").split(", ")) <= {"propext","Quot.sound","Classical.choice"},line
            else: assert "does not depend on any axioms" in line,line
        results[helper]={n:digest(stage/(n+".lean")) for n in [helper,client]}
        results[helper]["axioms"]=reports
    shutil.copy(HERE/"Controls.lean",stage);assert strict("--run","Controls.lean")== (HERE/"controls.txt").read_text()
    shutil.copy(HERE/"Count.lean",stage)
    names=["Patchelf.Elf.ClassPlacement","DirectCases","Cases"]
    moduleSets={x.split()[0]:set(x.split()[1:]) for x in strict("--run","Count.lean",*names).splitlines()}
    recorded=json.loads((HERE/"imports.json").read_text())
    assert {n:len(v) for n,v in moduleSets.items()}==recorded["stockDecoderModuleCounts"]
    delta=moduleSets["Cases"]-moduleSets["DirectCases"]-{"RangeWP","Cases"}
    assert sorted(delta)==recorded["sdkSuppliedOnlyToWPAtDecoder"]
    return results

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("sdk",type=Path)
    a.add_argument("--lower",type=Path,help="Optional previously verified eight-module lower; otherwise compile those eight sources from Git.")
    opts=a.parse_args()
    with tempfile.TemporaryDirectory(prefix="check-range-wp-") as tmp:
        result=run(opts.sdk,opts.lower.resolve() if opts.lower else None,Path(tmp))
        assert result==json.loads((HERE/"checked.json").read_text())
        print("Both exact reader specializations, prefix failure, ten outcomes and SDK import counts agree.")
