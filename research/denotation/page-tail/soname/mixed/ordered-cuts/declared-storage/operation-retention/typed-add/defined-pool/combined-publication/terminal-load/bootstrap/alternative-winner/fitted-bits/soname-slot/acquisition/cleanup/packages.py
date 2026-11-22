from pathlib import Path
import concurrent.futures,hashlib,json,os,re,runpy,shutil,subprocess,sys,tempfile
P=Path(__file__).resolve().parent
G=next(q for q in P.parents if q.name=="research")
R=G/"denotation/page-tail/soname/mixed/Run.lean"
BASH=Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash")
ZSTD=Path.home()/".mamba/envs/handheld/lib/libzstd.so.1.5.7"
def go(lib,d,name,cmd):
    src=BASH if name=="bash" else ZSTD
    ds=d/name;ds.mkdir();o=ds/"bin"/name;o.parent.mkdir()
    path=subprocess.check_output(["readelf","-d",src],text=True)
    original=re.search(r"\((?:RPATH|RUNPATH)\).*?\[(.*?)\]",path).group(1)
    args=["lean","--run",R,"--force-rpath","--set-rpath","$ORIGIN/../lib","--output",o,src]
    p=subprocess.run(args,env=os.environ|{"LEAN_PATH":str(lib)},capture_output=True,text=True,timeout=180)
    result={"source":hashlib.sha256(src.read_bytes()).hexdigest(),"status":p.returncode,"stderr":p.stderr}
    if p.returncode:return result
    o.chmod(0o755);b=o.read_bytes()
    result|={"sha":hashlib.sha256(b).hexdigest(),"old_spelling":b.count(original.encode()+b"\0")}
    if name=="bash":
        (ds/"lib").mkdir()
        for provider in ("libc.so.6","libdl.so.2"):shutil.copyfile(Path(original)/provider,ds/"lib"/provider)
        moved=d/"moved";ds.rename(moved);o=moved/"bin"/name
        pathdir=G/"production-cli-parity/dual-path-provider";sys.path.insert(0,str(pathdir))
        result["guest"]=runpy.run_path(str(pathdir/"installed_bash.py"))["guest"](o)
        m=re.search(r"/nix/store/([0-9a-z]{32})-",original);result["old_key_occurrences"]=b.count(m[1].encode())
    else:
        code="import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).ZSTD_versionNumber())"
        result["loader"]=int(subprocess.check_output([sys.executable,"-c",code,o]))
    return result
if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="observed-pools-") as tmp:
        dirs=[Path(tmp)/str(i) for i in range(2)];[p.mkdir() for p in dirs]
        with concurrent.futures.ThreadPoolExecutor(2) as ex:
            tasks=[(i,n,ex.submit(go,Path(v),dirs[i],n,None)) for i,v in enumerate(sys.argv[1:]) for n in ["bash","zstd"]]
            print(json.dumps({str((i,n)):r.result() for i,n,r in tasks},indent=2))
