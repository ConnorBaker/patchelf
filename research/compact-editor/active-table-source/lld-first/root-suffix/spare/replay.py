"""Read first RUNPATH from both compiled and active roots on linker-selected table capacities."""
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import tarfile
import tempfile

here = Path(__file__).resolve().parent
parent = runpy.run_path(str(here.parent/"check.py"))
h, run, sha, repo, sdk = (parent[k] for k in ("h","run","sha","repo","sdk"))
revision = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
native = "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"
editor, request = repo/"editor/.lake/build/bin/patchelf", h["REQUEST"]
cuts = "research/compact-editor/debug-source/stopped-view/source-cut/Cuts.lean"


def build(w):
    with tarfile.open(fileobj=io.BytesIO(run("git","-C",repo,"archive",revision,"editor").stdout)) as archive:
        archive.extractall(w,filter="data")
    proof = w/"editor/proofs"
    dep = proof/".lake/packages/batteries"
    dep.parent.mkdir(parents=True)
    run("git","clone","-q","--shared",repo/"editor/proofs/.lake/packages/batteries",dep)
    pin = json.loads((proof/"lake-manifest.json").read_text())["packages"][0]["rev"]
    run("git","-C",dep,"checkout","-q","--detach",pin)
    env = os.environ | {"PATH":str(sdk)+":"+os.environ["PATH"]}
    run("lake","build","+Slot","+Editor.TerminalRow",cwd=proof,env=env)
    env["LEAN_PATH"] = str(w)+":"+run("lake","env","printenv","LEAN_PATH",cwd=proof,env=env).stdout.decode().strip()
    source = run("git","-C",repo,"show",revision+":"+cuts).stdout
    assert source.count(b"\ndef main (") == 1
    (w/"Cuts.lean").write_bytes(source.split(b"\ndef main (")[0]+b"\n")
    for mod in ("Predict","CheckedSpare","Probe"): shutil.copyfile(here/(mod+".lean"),w/(mod+".lean"))
    for mod in ("Cuts","Predict","CheckedSpare"):
        r = run("lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean",cwd=w,env=env)
    run("leanchecker","--fresh","CheckedSpare",cwd=w,env=env)
    return env,r.stdout.decode().strip()


def layout(file):
    data = file.read_bytes()
    _,_,ps,ss = h["directory"](data)
    d, = [p for _,p in ps if p[0]==2]
    named, = [s for _,s in ss if s[1]==6]
    assert (d[2],d[3],d[5]) == (named[4],named[3],named[5])
    rows = list(h["DYN"].iter_unpack(data[d[2]:d[2]+d[5]]))
    live = next(i for i,(tag,_) in enumerate(rows) if tag==0)
    tags = dict(rows[:live])
    st = ss[named[6]][1]
    assert (tags[5],tags[10]) == (st[3],st[5])
    return {"root":d[3],"slots":len(rows),"live":live,"after_null":len(rows)-live-1,
            "paths":[[i,j] for i,(k,j) in enumerate(rows[:live]) if k==29],
            "pool":[st[4],tags[5],tags[10]],"sha256":sha(data)}


def compare(w,env,src,case,old="",official=False):
    before = layout(src)
    original = ({"stdout":run(src).stdout.decode()} if official else parent["read_guest"](src,old))
    params = env | {"SPARE_SOURCE":str(src),"SPARE_REQUEST":request}
    lines = run("lean","-DwarningAsError=true",w/"Probe.lean",cwd=w,env=params).stdout.decode().splitlines()
    ev = dict(z.split("=",1) for z in lines)
    if official: assert original["stdout"]=="42" and before["sha256"]=="a066a8b40f18081ac36273a673ec4ea623b3543f66ede30bc782af98215e71ed"
    else: assert original["status"]==0 and f"linked={old} active={old} value=42" in original["stdout"]
    assert (ev["fitting"]=="yes")==bool(old)
    if not old:
        assert not before["paths"]
        assert (ev["original_head"]==ev["original_stop"]=="yes") == (before["after_null"]>0)
    record = {"original":before,"original_guest":original,"certificate":ev}
    results = []
    for printed in (False,True):
        dest = w/(case+str(printed))
        dest.write_bytes(b"original destination")
        r = run(editor,*(["--print-rpath"] if printed else []),"--set-rpath",request,"--output",dest,src,check=False)
        assert r.stdout==((old+"\n").encode() if printed else b"")
        results.append((r.returncode,r.stderr,dest.read_bytes()))
    assert results[0]==results[1]
    status,reason,data = results[0]
    record["command"] = {"status":status,"error":reason.decode().strip(),"old_print":old+"\n"}
    inplace = w/(case+"-inplace")
    inplace.write_bytes(src.read_bytes())
    r = run(editor,"--set-rpath",request,inplace,check=False)
    assert (r.returncode,r.stdout,r.stderr)==(status,b"",reason)
    if case.startswith("lld"):
        assert status==1 and b"no suitable startup DYNAMIC mapping" in reason
        assert data==b"original destination" and inplace.read_bytes()==src.read_bytes()
        return record
    assert status==0 and data==inplace.read_bytes()
    dest.chmod(0o755)
    after = layout(dest)
    process = parent["read_guest"](dest,request)
    assert run(editor,"--print-rpath",dest).stdout==request.encode()+b"\n"
    joint = before["after_null"]>0
    assert (after["root"]==before["root"])==joint and (process["status"]==0)==joint
    linked = request if joint else ""
    assert process["stdout"]==f"linked_table={hex(before['root'])} active_table={hex(after['root'])} linked={linked} active={request} value=42"
    if old: predicted = Path(str(src)+".fitting")
    elif joint:
        assert ev["staged_head"]==ev["staged_stop"]=="yes" and ev["pool_tail"]=="176,false"
        assert after["paths"]==[[0,before["pool"][2]]]
        predicted = Path(str(src)+".predicted")
    else: predicted = None
    if predicted: assert predicted.read_bytes()==data
    record.update(output=after,process=process,complete_prediction=predicted is not None)
    return record


def matrix(w,env):
    h["sources"](w)
    cases = {}
    for linker,num,old in (("bfd",0,""),("bfd",1,""),("bfd",2,""),("bfd",None,""),("bfd",1,"/short"),("lld",None,"")):
        src = w/"reader"
        for suffix in (".predicted",".fitting"): Path(str(src)+suffix).unlink(missing_ok=True)
        extra = ["-Wl,--spare-dynamic-tags="+str(num)] if num is not None else []
        if old: extra.append("-Wl,-rpath,"+old)
        run("cc","-O0","-no-pie","-fno-pie","-fuse-ld="+linker,"-rdynamic","-Wl,--version-script=vexe.map",
            *extra,"-o",src.name,here.parents[1]/"linked-reader.c",cwd=w)
        case = linker+("-default" if num is None else "-"+str(num))+("-existing" if old else "")
        cases[case] = compare(w,env,src,case,old)
    cases["lld-upstream"] = compare(w,env,w/"vexe-lld","lld-upstream",official=True)
    assert [cases["bfd-"+k]["original"]["after_null"] for k in ("0","1","2","default")]==[0,1,2,5]
    return cases


if __name__ == "__main__":
    assert sha(editor.read_bytes())==native
    with tempfile.TemporaryDirectory(prefix="patchelf-spare-source-") as tmp:
        w = Path(tmp)
        env,kernel = build(w)
        print(json.dumps({"source":revision,"native":native,"axioms":kernel,"cases":matrix(w,env)},indent=2,sort_keys=True))
