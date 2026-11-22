"""Compare two bound VMs on an unregistered and a registered read of obsolete pool bytes."""
import hashlib,json,os,runpy,shutil,struct,subprocess,sys,tempfile
from pathlib import Path
P=Path(__file__).resolve().parent
G=next(d for d in P.parents if d.name=="research")
RUN=G/"denotation/page-tail/soname/mixed/Run.lean"
OBS=P.parents[3]/"source-selection"
def run(w,old,new):
    runpy.run_path(str(P.parents[2]/"inputs.py"))["make"](w)
    runpy.run_path(str(P.parent/"fixture.py"))["generate"](w)
    sha=lambda b:hashlib.sha256(b).hexdigest()
    def invoke(cmd,env):
        return subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True,timeout=180)
    def image(f):
        d=f.read_bytes()
        if d==b"sentinel":return "sentinel"
        f.chmod(0o755)
        names=subprocess.check_output(["readelf","-d",f],text=True)
        return dict(sha256=sha(d),names=[t.strip().split("(",1)[1] for t in names.splitlines() if "(SONAME)" in t or "(RPATH)" in t or "(RUNPATH)" in t],
                    kernel=subprocess.run([f],timeout=5).returncode,old_slot=d[328:336].hex(),
                    symbol= subprocess.check_output([sys.executable,"-B",P.parent.parent/"replay.py","resident",f,"/original/long"],text=True).strip())
    for i in [8,16]:
        b=bytearray((w/f"path-{i}").read_bytes())
        field,=struct.unpack_from("<I",b,0x168);struct.pack_into("<I",b,0x168,(field&~(4095<<10))|(328<<10))
        (w/f"watch-{i}").write_bytes(b); struct.pack_into("<Q",b,448,1);(w/f"current-{i}").write_bytes(b)
    rows={}
    for label,tier in [("prior",old),("cleanup",new)]:
        work=w/label;work.mkdir();shutil.copyfile(OBS/"EntryObservation.lean",work/"EntryObservation.lean")
        env=os.environ|{"LEAN_PATH":str(tier)}
        subprocess.run(["lean","-DwarningAsError=true","-o","EntryObservation.olean","EntryObservation.lean"],
                       cwd=work,env=env,check=True)
        env["LEAN_PATH"]=str(work)+":"+str(tier)
        for owner in [8,16]:
            src=w/f"watch-{owner}";current=w/f"current-{owner}";dest=w/"dest"
            rows[f"source-{owner}"]=image(src)
            def call(key,args):
                dest.write_bytes(b"sentinel")
                result=invoke(["lean","--run",*args],env)
                rows[f"{label}-{owner}-{key}"]=[result.returncode,result.stderr.strip(),image(dest)]
                return result.returncode
            for mode in ["plain","moved"]:
                for external in ["yes","no"]:
                    assert call(f"direct-{mode}-{external}",[P/"Cleanup.lean",src,current,dest,mode,external])==0
            for force in [[],["--force-rpath"]]:
                key="run" if not force else "force"
                flags=[*force,"--set-rpath","/original/long","--output",dest,src]
                call(key,[RUN,*flags])
            for ctx in ["bit","byte"]:
                call(ctx,[OBS/"BitCommand.lean","command",ctx,src,*flags])
    for label,expected in [("prior",0),("cleanup",1)]:
        for mode in ["run","force"]:
            rc,_,out=rows[f"{label}-8-{mode}"];assert rc==0 and out["kernel"]==expected and out["symbol"]=="True"
        for ctx in ["bit","byte"]:assert rows[f"{label}-8-{ctx}"][0]==expected
    return rows
if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="cleanup-sites-") as scratch:
        print(json.dumps(run(Path(scratch),Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()),indent=2))
