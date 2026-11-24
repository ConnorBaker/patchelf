"""Run the change diagnostic together with the cache resolver and real libpng provider."""
from pathlib import Path
import gzip,json,struct,sys
here=Path(__file__).resolve().parent
root=next(p for p in here.parents if (p/"editor/Editor/Dynamic.lean").exists())
prev,new,ref,output=(Path(v).resolve() for v in sys.argv[1:])
source_file=root/"research/compact-editor/shared-path-inventory/no-clobber/path-erasure/package/nix.py"
source=source_file.read_text().split("    requests=")[0]
sys.argv=[str(source_file),prev,new,ref,output,root]

def both(file):
    b=file.read_bytes()
    h,ps,ss=directory(b)
    dyn=ss[b".dynamic"][2]
    section=next(s for i,_,s in ss.values() if i==dyn[6])
    def rows(at,size):
        r=[]
        for t,n in struct.iter_unpack("<QQ",b[at:at+size]):
            if t==0: break
            r.append((t,n))
        return r
    def paths(rr,at):
        return [[t,b[at+v:].split(b"\0",1)[0].decode()] for t,v in rr if t in (15,29)]
    p,=[p for _,p in ps if p[0]==2]
    rr=rows(p[2],p[5])
    va,=[v for t,v in rr if t==5]
    at,=[p[2]+va-p[3] for _,p in ps if p[0]==1 and p[3]<=va<p[3]+p[5]]
    return {"named":paths(rows(dyn[4],dyn[5]),section[4]),"program":paths(rr,at),
            "named_dynstr":section[4],"mapped_dynstr":at}

def debug_cases():
    private=w/"private"
    private.mkdir()
    link=private/"libz.so.1"
    initial=both(pristine)
    assert initial["named"]==initial["program"]==[[29,original]]
    data["original_readers"]=initial
    for label,tool in tools.items():
        cases=data["cases"][label]={}
        for kind,newpath in (("changed","$ORIGIN/private:"+original),("identity",original)):
            dst=w/"result.so"
            args=["--print-rpath","--print-needed","--set-rpath",newpath,"--build-resolution-cache","--output",dst,pristine]
            quiet=run(tool,*args)
            expected=dst.read_bytes()
            dst.write_bytes(b"destination sentinel")
            traced=run(tool,"--debug",*args)
            assert dst.read_bytes()==expected and quiet.stdout==traced.stdout==original.encode()+b"\n"+needed
            lines=traced.stderr.decode().replace(tmp,"$WORK").splitlines()
            changes=[s for s in lines if s.startswith("new rpath is '")]
            assert changes==([f"new rpath is '{newpath}'"] if label!="previous" and kind=="changed" else [])
            resolved=next(i for i,s in enumerate(lines) if s.startswith("resolved libz.so.1 to "))
            written=next(i for i,s in enumerate(lines) if s.startswith("writing "))
            assert resolved<written and (not changes or lines.index(changes[0])<resolved)
            active=both(dst)
            assert active["named"]==active["program"]==[[29,newpath]]
            link.symlink_to(alternate)
            present=observe(dst,alternate if kind=="changed" else first)
            link.unlink()
            removed=observe(dst,first)
            assert present["cache"]==removed["cache"] and present["cache"]
            cases[kind]={"stdout":traced.stdout.decode(),"quiet_stderr":quiet.stderr.decode().replace(tmp,"$WORK"),
                         "trace":lines,"sha256":sha(expected),"readers":active,"present":present,"withdrawn":removed}
exec(compile(source+"    debug_cases()\n",str(source_file),"exec"),globals())
output.write_bytes(gzip.compress((json.dumps(data,indent=2,sort_keys=True)+"\n").encode(),mtime=0))
