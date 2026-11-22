"""Run with three flat VM tiers: original 151, prior SONAME e7f, candidate 6b72."""
import concurrent.futures, hashlib, json, os, runpy, subprocess, sys, tempfile
from pathlib import Path

P=Path(__file__).resolve().parent
RUN=next(p for p in P.parents if p.name=="mixed")/"Run.lean"
def sha(data):return hashlib.sha256(data).hexdigest()
def test(work, tiers):
    runpy.run_path(str(P.parent.parent/"inputs.py"))["make"](work)
    runpy.run_path(str(P/"fixture.py"))["generate"](work)
    (work/"map").write_text("sampled renamed\n")
    def invoke(tier,driver,*args):
        return subprocess.run(["lean","--run",driver,*args],cwd=work,capture_output=True,
                              env=dict(os.environ,LEAN_PATH=str(tier)),timeout=70)
    def item(job):
        label,tier,name,kind,raw=job;src=work/name
        dest=work/(label+"-"+name+"-"+kind+"-"+raw)
        if kind=="role":
            p=invoke(tier,P/"Probe.lean",raw,src)
            return (label,name,kind,raw,p.returncode,sha(p.stdout) if raw=="meaning" else p.stdout.decode().strip(),p.stderr.decode())
        if kind=="resources":
            p=invoke(tier,P/"Resources.lean",src)
            return (label,name,kind,raw,p.returncode,p.stdout.decode().strip(),p.stderr.decode())
        if kind=="validate":
            p=invoke(tier,RUN,"validate",src)
            return (label,name,kind,raw,p.returncode)
        dest.write_bytes(b"destination sentinel");dest.chmod(0o755)
        p=invoke(tier,RUN,"--"+kind,raw,"--output",dest,src)
        data=dest.read_bytes()
        assert not p.returncode or data==b"destination sentinel"
        result=dict(status=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode(),sha=sha(data))
        if not p.returncode:
            result["entry"]=subprocess.run([dest],timeout=4).returncode
            read=subprocess.check_output(["readelf","-d",dest],text=True)
            result["names"]=[s.strip().split("(",1)[1] for s in read.splitlines() if "(SONAME)" in s or "(RPATH)" in s or "(RUNPATH)" in s]
            if kind=="set-soname":
                result["resident"]=subprocess.check_output([sys.executable,"-B",P.parent/"replay.py","resident",dest,raw],text=True).strip()
        return (label,name,kind,raw,result)

    jobs=[]
    for label,t in tiers.items():
        for n in ["soname-8","soname-16","same-unallocated","separate-unallocated","soname-0","soname-15"]:
            jobs += [(label,t,n,"role","meaning")]
            if label=="new":jobs += [(label,t,n,"resources","reads")]
        if label=="151":continue
        for n in ["watched","soname-src"]:
            jobs += [(label,t,n,"set-soname",v) for v in ["x","sampled","libsample.so"]]
        for n in ["soname-8","soname-16","same-unallocated","separate-unallocated"]:
            jobs += [(label,t,n,"set-soname","1234567"),(label,t,n,"validate","")]
        for n in ["path-8","path-16"]:
            jobs += [(label,t,n,"role","slot"),(label,t,n,"set-rpath","x")]
        jobs += [(label,t,"watched","role","capacity"),(label,t,"watched","rename-dynamic-symbols","map")]
    with concurrent.futures.ThreadPoolExecutor(3) as ex: rows=list(ex.map(item,jobs))
    get={(r[0],r[1],r[2],r[3]):r[4:] for r in rows}
    for n in ["soname-8","soname-16","same-unallocated","separate-unallocated","soname-0","soname-15"]:
        assert get["151",n,"role","meaning"]==get["new",n,"role","meaning"]
    assert get["new","soname-0","role","meaning"]!=get["new","soname-15","role","meaning"]
    assert get["new","same-unallocated","role","meaning"]==get["new","separate-unallocated","role","meaning"]
    for n in ["watched","soname-src"]:
        for v in ["x","sampled","libsample.so"]:
            assert get["old",n,"set-soname",v]==get["new",n,"set-soname",v]
    for n in ["soname-8","soname-16","separate-unallocated"]:
        z=get["new",n,"set-soname","1234567"][0];assert z["status"]==z["entry"]==0 and z["resident"]=="True"
    assert get["new","same-unallocated","set-soname","1234567"][0]["status"]==1
    assert get["new","path-8","role","slot"][0]==0 and get["new","path-16","role","slot"][0]==1
    return rows
if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="located-names-") as d:
        print(json.dumps(test(Path(d),dict(zip(["151","old","new"],map(Path,sys.argv[1:]),strict=True))),indent=2))
