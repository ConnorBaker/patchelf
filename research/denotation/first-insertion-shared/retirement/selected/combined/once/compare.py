"""Compare joint SET/NODEFLIB dispatch, raw subscribers and relocated packages."""
import argparse
import gzip
import json
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SELECTED = HERE.parents[1]
controls = runpy.run_path(str(SELECTED/"shared/joint-source/controls/check.py"))
p = controls["p"]
old = json.loads(gzip.decompress((SELECTED/"shared/joint-source/controls/results.json.gz").read_bytes()))


def compare(work, editors):
    original_dir = work/"originals"
    private = work/"package/private"
    private.mkdir(parents=True)
    original_dir.mkdir()
    lib = private/p["soname"]
    libc=p["support"]["libdir"]
    p["run"](editors["selected"],"--set-soname",p["soname"],"--output",lib,p["support"]["installed"].PROVIDERS["lib"])
    shutil.copyfile(p["HERE"]/"client.c",work/"client.c")
    fixtures = controls["fixed_layout"](work,original_dir)
    assert all(p["sha"](f)==old["cases"][n]["sha256"] for n,f in fixtures.items())
    fixtures["declared-64"] = controls["declared_alignment"](fixtures["fixed-0"],original_dir)["declared-64"]
    _, rows = p["support"]["table"](fixtures["fixed-2"])
    for disp in (0,1):
        dest = original_dir/f"null-{disp}"
        p["add_subscriber"](fixtures["fixed-2"],dest,-((len(rows)-1)*16+disp))
        fixtures[dest.name]=dest
    app=work/"package/app"
    result={}
    for label,src in fixtures.items():
        needed=p["run"](editors["selected"],"--print-needed",src).stdout.decode()
        assert p["soname"] in needed
        rec={"source":p["sha"](src),"needed":needed,"original":controls["readings"](src),
             "original_process":p["process"](src,[private]),"roles":{}}
        for name,exe in editors.items():
            rec["roles"][name]={}
            for mode in ("runpath","rpath"):
                path=["--set-rpath","$ORIGIN/private"]+(["--force-rpath"] if mode=="rpath" else [])
                flag=["--no-default-lib"]
                requests={"joint":path+flag,"reverse":flag+path,"path-print":["--print-rpath"]+path+flag,
                          "needed-print":["--print-needed"]+flag+path,"both-prints":["--print-rpath","--print-needed"]+path+flag,
                          "debug":["--debug","--print-rpath","--print-needed"]+flag+path,
                          "path":path,"flag":flag,"keep":["--no-clobber-old-sections"]+path+flag}
                commands={}
                for key,argv in requests.items():
                    shutil.copyfile(src,app)
                    app.chmod(0o755)
                    r=p["run"](exe,*argv,"app",cwd=app.parent,env={"LC_ALL":"C"},check=False)
                    item={"exit":r.returncode,"stdout":r.stdout.decode(),"stderr":r.stderr.decode(),"file":p["sha"](app)}
                    if r.returncode:
                        assert r.returncode==1 and item["file"]==rec["source"]
                    elif key=="joint":
                        _,active=p["support"]["table"](app)
                        assert any(t==(15 if mode=="rpath" else 29) for t,_ in active)
                        assert (0x6ffffffb,2048) in active
                        item.update(readings=controls["readings"](app),debugger=controls["debugger"](app,src,private,libc),
                                    process=p["process"](app,[libc]),default=p["process"](app,[]),
                                    named=p["run"](exe,"--print-rpath","--print-needed",app).stdout.decode())
                        assert item["named"]=="$ORIGIN/private\n"+needed
                        assert item["default"]=={"missing":"libc.so.6","exit":127}
                        moved=app.parent.rename(work/"relocated")
                        try:
                            item["moved"]=p["process"](moved/"app",[libc])
                            assert item["moved"]==item["process"]
                            (moved/"private"/p["soname"]).rename(work/"withdrawn")
                            try: item["withdrawn"]=p["process"](moved/"app",[libc])
                            finally: (work/"withdrawn").rename(moved/"private"/p["soname"])
                            assert item["withdrawn"]=={"missing":p["soname"],"exit":127}
                        finally: moved.rename(app.parent)
                    commands[key]=item
                primary=commands["joint"]
                assert all(commands[k]["file"]==primary["file"] and commands[k]["exit"]==primary["exit"]
                           for k in ("reverse","path-print","needed-print","both-prints","debug")), (label,name,mode,commands)
                if not primary["exit"]: assert commands["both-prints"]["stdout"]=="\n"+needed
                rec["roles"][name][mode]=commands
        result[label]=rec
    return {"base":"5d147ccf3","patch_sha256":{x.name:p["sha"](x) for x in (HERE.parent/"direct.patch",HERE.parent/"registered.patch",HERE/"once.patch")},
            "natives":{key:p["sha"](b) for key,b in editors.items()},
            "costs":{key:p["h"]["cost"](b) for key,b in editors.items()},
            "fixed_operand":runpy.run_path(str(HERE/"fixed_word.py"))["check"](work,editors,p,controls),
            "fixture_provider":p["sha"](lib),"packages":result}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for binary in ["selected","twice","once"]:ap.add_argument(binary,type=Path)
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    with TemporaryDirectory(prefix="patchelf-phase-comparison-") as t:
        report=compare(Path(t),{k:getattr(args,k).resolve(strict=True) for k in ["selected","twice","once"]})
        args.output.write_bytes(gzip.compress((json.dumps(report,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
