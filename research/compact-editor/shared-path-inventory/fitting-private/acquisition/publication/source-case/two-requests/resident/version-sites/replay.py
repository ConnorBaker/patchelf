"""Rebuild both GNU version-field interpretations and the two public file clients."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from materialize import direct
from observations import compare,section

HERE=Path(__file__).resolve().parent
REPO=next(p for p in HERE.parents if (p/"editor/proofs").is_dir())
RES=HERE.parent
VIEW=RES.parents[2]/"object-frame/marker/View.lean"
RELEASE="d2591cc91f91c14bfb883272c2eab73471d89c1c"
BASE="739dacf52a5237640f62778ef66c327d8e7481ea81cc3fc8a7aa321955f505c6"
STAGED="913e5d2dfcbae81ea2157449024241c1bbf308b999b06390c9c3595ffc8b7cbb"
CLIENTS="OneInput Resident Winner Roster Public Complete Slot Published AbiFile FlagFile ClearFile Warning Audit File Finish Projected Case Fixture Finite".split()
sys.path.insert(0,str(RES))
from build import make
from data import quote

def run(args,**kw):return subprocess.run(args,check=True,**kw)

def get(rev,path):
    return run(["git","-C",REPO,"show",rev+":"+str(path.relative_to(REPO))],capture_output=True).stdout

def editor(work,patched):
    work.mkdir(exist_ok=True)
    archive=run(["git","-C",REPO,"archive",RELEASE,"editor"],capture_output=True).stdout
    run(["tar","-x"],cwd=work,input=archive)
    if patched:run(["patch","--fuzz=0","-p1","-i",HERE/"staged.patch"],cwd=work)
    ed=work/"editor";run(["lake","build","patchelf"],cwd=ed)
    assert sha256((ed/".lake/build/bin/patchelf").read_bytes()).hexdigest()==(STAGED if patched else BASE)
    run(["lake","build"],cwd=ed/"proofs")
    return ed

def environment(work,ed):
    return dict(os.environ,LEAN_PATH=os.pathsep.join(str(s) for s in
        [work,ed/".lake/build/lib/lean",ed/"proofs/.lake/build/lib/lean",ed/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))

def compile(work,ed,mods):
    env=environment(work,ed)
    for m in mods:run(["lean","-DwarningAsError=true","-DmaxHeartbeats=1500000","-o",m+".olean",m+".lean"],cwd=work,env=env)

def client_files(work,ed,fixture):
    for p in (ed/"proofs").glob("*.lean"):shutil.copy2(p,work/p.name)
    for n in ["Resident","Winner","File","Finish","Projected","Case","Finite"]:
        (work/(n+".lean")).write_bytes(get("9c788bc78",RES/(n+".lean")))
    run(["patch","--fuzz=0","-p0"],cwd=work,input=get("9c788bc78",RES/"io.patch"))
    if fixture!=work/"Fixture.lean":shutil.copy2(fixture,work/"Fixture.lean")
    compile(work,ed,CLIENTS)

def replay(work):
    oldwork=work/"selected-stage";old=editor(oldwork,False);new=editor(work,True)
    for p in HERE.glob("*.lean"):shutil.copy2(p,work/p.name)
    (work/"Legacy.lean").write_text((old/"Editor/Versions.lean").read_text().replace("Editor.Versions","Editor.LegacyVersions"))
    (work/"View.lean").write_bytes(get("d887daadb",VIEW))
    make(work,new/".lake/build/bin/patchelf");quote(work)
    client_files(work,new,work/"Fixture.lean")
    compile(work,new,["View","Evaluation","SourceValues","Optic","Sites","Legacy","Compat","After","PackageVersion","Traces"])
    (work/"Joint.lean").write_text("import Audit\nimport Compat\nimport After\nimport PackageVersion\n")
    compile(work,new,["Joint"]);run(["leanchecker","--fresh","Joint"],cwd=work,env=environment(work,new))
    direct(work,oldwork)
    for n in ["OriginalAfter","View"]:shutil.copy2(work/(n+".lean"),oldwork/(n+".lean"))
    pv=(work/"PackageVersion.lean").read_text().replace("import SourceValues","import OriginalAfter").replace("(sites f src.size","(VersionSurface.sites f src.size").replace("have nums := sourceValues","have nums := originalAfter")
    (oldwork/"PackageVersion.lean").write_text(pv)
    client_files(oldwork,old,work/"Fixture.lean")
    compile(oldwork,old,["VersionSurface","Evaluation","View","SourceValues","Optic","Sites","Compat","OriginalAfter","PackageVersion"])
    (oldwork/"Joint.lean").write_text("import Audit\nimport PackageVersion\n")
    compile(oldwork,old,["Joint"]);run(["leanchecker","--fresh","Joint"],cwd=oldwork,env=environment(oldwork,old))
    samples=compare(work,REPO,old,new)
    ver=work/"fitting/pair/libx.so";blob=ver.read_bytes();v=section(blob,0x6ffffffd)
    aux=int.from_bytes(blob[v[4]+12:v[4]+16],"little")
    for row in [(work/"installed/high.so",616,32,1,620,"need"),*samples,(ver,v[4],v[5],v[7],v[4]+aux,"def")]:
        result=run(["lean","--run","Traces.lean",*(str(x) for x in row)],cwd=work,env=environment(work,new),capture_output=True,text=True)
        lines=result.stdout.replace("\n "," ").strip().splitlines()
        assert len(lines)==3 and lines[0].split(";")[0].split(" ",1)[1]==lines[1].split(";")[0].split(" ",1)[1]
        assert lines[0].endswith("permits false") and lines[2].endswith("permits true")
        assert lines[1].endswith("permits true" if row[0].name=="malformed.so" else "permits false")
        print(row[0].name,*lines,sep="\n")

if __name__=="__main__":
    with TemporaryDirectory(prefix="patchelf-version-sites-") as work:replay(Path(work))
