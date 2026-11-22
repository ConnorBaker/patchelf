"""Rebuild only causal product reverses from certified 15113183's base.py directory."""
from pathlib import Path
import gzip,hashlib,json,os,re,shutil,subprocess,sys,tempfile
from controls import test
P=Path(__file__).resolve().parent
ORIG="15113183d0e1407909d782276815249138fb1c73"
OLD="e7f1204cb726cc47fe101db2949982a5d64fc757"
NEW="6b72ff131c5eb30d41467fc4dd14aa7f77708664"
def tier(base,w,repo,prior,product,src,lib):
    w.mkdir();dst=w/"lib";shutil.copytree(lib,dst,copy_function=os.link)
    s=w/"src";shutil.copytree(src,s,copy_function=os.link)
    git=lambda *a:subprocess.check_output(["git","-C",repo,*a])
    (w/"version").write_bytes(git("show",product+":version"))
    chosen=set()
    for file in git("diff","--name-only",prior,product,"--","lean/Patchelf").decode().splitlines():
        path=file.removeprefix("lean/");f=s/path; f.unlink();f.write_bytes(git("show",product+":"+file));chosen.add(path[:-5].replace("/","."))
    sources={str(f.relative_to(s))[:-5].replace("/","."):f for f in s.rglob("*.lean")}
    imports={n:set(re.findall(r"^(?:public )?import (?:all )?([\w.]+)",f.read_text(),re.M))&sources.keys() for n,f in sources.items()}
    while (nxt:=chosen|{n for n in imports if imports[n]&chosen})!=chosen:chosen=nxt
    while chosen:
        n=min(n for n in chosen if not imports[n]&chosen);f=dst/n.replace(".","/")
        for ext in (".olean",".olean.private",".olean.server",".ir"):f.with_suffix(ext).unlink(missing_ok=True)
        subprocess.run(["lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),sources[n].relative_to(s)],
                       cwd=s,env=os.environ|{"LEAN_PATH":str(dst)},check=True)
        chosen.remove(n)
    return s,dst
def main(base,repo,w):
    pins=json.loads(gzip.decompress((P.parent/"parent-vm.json.gz").read_bytes()))
    for n,exts in pins["facets"].items():
        for ext,sha in exts.items():
            assert hashlib.sha256((base/"lib"/(n.replace(".","/")+ext)).read_bytes()).hexdigest()==sha
    osrc,old=tier(base,w/"prior",repo,ORIG,OLD,base/"src",base/"lib")
    nsrc,new=tier(base,w/"next",repo,OLD,NEW,osrc,old)
    shutil.copyfile(P/"Laws.lean",w/"Laws.lean")
    env=os.environ|{"LEAN_PATH":str(w)+":"+str(new)}
    subprocess.run(["lean","-DwarningAsError=true","-o","Laws.olean","Laws.lean"],cwd=w,env=env,check=True)
    subprocess.run(["leanchecker","--fresh","Laws"],cwd=w,env=env,check=True)
    data=w/"fixtures";data.mkdir()
    got=test(data,{"151":base/"lib","old":old,"new":new})
    assert json.loads(json.dumps(got))==json.loads(gzip.decompress((P/"observed.json.gz").read_bytes()))
    if "--cleanup" in sys.argv or "--choice" in sys.argv:
        import runpy
        cs="9bb86b93a57cb3179bc84ab0610821fc613afc47"
        _,trial=tier(base,w/"cleanup-tier",repo,NEW,cs,nsrc,new)
        scratch=w/"cleanup-fixtures";scratch.mkdir()
        results=runpy.run_path(str(P/"cleanup/control.py"))["run"](scratch,new,trial)
        assert results==json.loads(gzip.decompress((P/"cleanup/consumers.json.gz").read_bytes()))
        if "--choice" in sys.argv:
            packet=P/"cleanup/choice"
            work=w/"choice-cases";work.mkdir()
            check=runpy.run_path(str(packet/"replay.py"))["run"](work,trial,"--register" in sys.argv)
            expected=json.loads(gzip.decompress((packet/"registered.json.gz").read_bytes()))
            if "--register" not in sys.argv:
                expected={k:{n:v for n,v in row.items() if n not in ("libseccomp","storeOutput")}
                          for k,row in expected.items() if not k.endswith("/source")}
            assert check==expected
    print("Verified both reader laws and",len(got),"observations.")
if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="acquire-pools-") as d:
        main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),Path(d))
