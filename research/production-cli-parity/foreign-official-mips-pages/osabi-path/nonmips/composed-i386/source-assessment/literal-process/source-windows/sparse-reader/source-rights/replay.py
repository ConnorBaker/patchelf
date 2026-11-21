"""Use the sparse-reader candidate resource prefix and the unchanged 8cc parent prefixes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from fixtures import build

here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
for x in ["sdk","repo","candidate","model","outer","published","product"]:
    parser.add_argument("--"+x,required=True,type=Path)
a=parser.parse_args()
sdk=a.sdk.resolve()/"bin"; new=a.candidate.resolve()
parents=[a.published.resolve(),a.outer.resolve(),a.model.resolve(),a.product.resolve()]
def run(mod,stage,tiers,save=True):
    cmd=[sdk/"lean","-DwarningAsError=true"]
    if save: cmd+=["-o",mod+".olean"]
    return subprocess.check_output([*cmd,mod+".lean"],cwd=stage,text=True,env=env(stage,tiers))
def env(stage,tiers):
    return dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[stage,*tiers])),PATH=str(sdk)+os.pathsep+os.environ["PATH"],I386_DIR=str(tmp))
def verify(stage,ledger):
    for m,row in json.loads((here/ledger).read_text()).items():
        for ext,k in [(".lean","source"),(".olean","olean")]:
            assert hashlib.sha256((stage/(m+ext)).read_bytes()).hexdigest()==row[k],m
with tempfile.TemporaryDirectory() as scratch:
    tmp=Path(scratch)
    build(a.repo.resolve(),tmp)
    for legacy in [False,True]:
        stage=tmp/("unchanged" if legacy else "candidate");stage.mkdir()
        tiers=parents if legacy else [new]
        for m in ["DirectoryRead","SourceRights","NoteRights","Inputs","Commands","WholeMinimal"]:
            shutil.copyfile(here/(m+".lean"),stage/(m+".lean"))
        if legacy:
            subprocess.run(["python3",here/"generate.py",here,new/"Patchelf/Elf/StoredNeeded.lean",stage,here.parent],check=True)
            for m in ["CacheProgram","ConcreteCache"]:run(m,stage,tiers)
        for m in ["DirectoryRead","NoteRights","SourceRights"]:run(m,stage,tiers)
        subprocess.run([sdk/"leanchecker","SourceRights"],cwd=stage,env=env(stage,tiers),check=True)
        cmd=(stage/"Inputs.lean").read_text()
        if legacy:
            cmd=cmd.replace("(tables p.size).readWith","(CacheProgram.tables p.size).readWith").replace("extract (p.cacheReads input g)","extract ((noRuntimeCache p.out.size).run p.out)")
            (stage/"Inputs.lean").write_text(cmd)
        assert run("Inputs",stage,tiers,False)==(here/"headers.log").read_text()
        if legacy:
            assert run("Commands",stage,tiers,False)==(here/"main.log").read_text()
            verify(stage,"unchanged-bindings.json")
        else:
            subprocess.run(["python3",here/"whole.py",here,stage],check=True)
            for m in ["WholeMinimal","WholeRights"]:run(m,stage,tiers)
            subprocess.run([sdk/"leanchecker","WholeRights"],cwd=stage,env=env(stage,tiers),check=True)
            (stage/"WholeInputs.lean").write_text(cmd.replace("import SourceRights","import WholeRights").replace("CacheRights.admit ","CacheRights.admitWhole "))
            assert run("WholeInputs",stage,tiers,False)==(here/"whole.log").read_text()
            verify(stage,"candidate-bindings.json")
        # Same direct resource declarations; check the narrower standalone import surface.
        source=stage/"SourceRights.lean"
        source.write_text(source.read_text().replace("import PublicationResources","import WindowCache"))
        run("SourceRights",stage,tiers)
        subprocess.run([sdk/"leanchecker","SourceRights"],cwd=stage,env=env(stage,tiers),check=True)
        expected = (
            "2d37598fbfddb7e7eed4ff321d6fe63178bac8a7092f3fc8c93b6e0abe44e08b" if legacy else
            "1766a34a1e40a50d86667bb0fb73abd26d3b005303a03b13b5624a003445a935"
        )
        assert hashlib.sha256((stage/"SourceRights.olean").read_bytes()).hexdigest()==expected
print("Both source producers, the whole-byte comparator, 32 sources/requests and literal outcomes matched")
