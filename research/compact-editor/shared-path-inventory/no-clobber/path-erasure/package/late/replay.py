"""Late operations on Nix libpng with an initially present RUNPATH."""
import gzip, hashlib, json, os, struct, subprocess, sys
from pathlib import Path
if sys.argv[1]=="--call":
    import ctypes
    print(getattr(ctypes.CDLL(sys.argv[2]),sys.argv[3])())
    sys.exit()
root,box,output=(Path(s).resolve() for s in sys.argv[1:])
late_tools={k:box/k for k in ("selected","delete","checked","compact","joined","cpp")}
def sha(b): return hashlib.sha256(b).hexdigest()
result={"editors":{k:sha(p.read_bytes()) for k,p in late_tools.items()},"cases":{}}
parent=Path(__file__).resolve().parent.parent
prep=(parent/"nix.py").read_text()
prep=prep[:prep.index("    requests=")]
sys.argv=[str(parent/"nix.py"),late_tools["selected"],late_tools["checked"],late_tools["cpp"],output,root]
def inspect(file):
    b=file.read_bytes()
    h,ps,ss=directory(b)
    dyn=ss[b".dynamic"][2]
    strings=next(s for i,_,s in ss.values() if i==dyn[6])
    def rows(start,size):
        r=[]
        for tag,val in struct.iter_unpack("<QQ",b[start:start+size]):
            if not tag: break
            r.append((tag,val))
        return r
    def names(r,at):
        return [[t,b[at+v:].split(b"\0",1)[0].decode()] for t,v in r if t in (15,29)]
    dynph,=[p for _,p in ps if p[0]==2]
    live=rows(dynph[2],dynph[5])
    va,=[v for t,v in live if t==5]
    at,=[p[2]+va-p[3] for _,p in ps if p[0]==1 and p[3]<=va<p[3]+p[5]]
    syms=ss[b".dynsym"][2]; vers=ss[b".gnu.version"][2]
    symbols={}
    for i in range(syms[5]//syms[9]):
        offset=struct.unpack_from("<I",b,syms[4]+i*syms[9])[0]
        nm=b[at+offset:].split(b"\0",1)[0]
        if nm in (b"png_access_version_number",b"private_png_version"):
            symbols[nm.decode()]=struct.unpack_from("<H",b,vers[4]+2*i)[0]
    table=ss[b".shstrtab"][2]
    return {"named":names(rows(dyn[4],dyn[5]),strings[4]),"program":names(live,at),"pool":[at,strings[5]],
            "symbols":symbols,"shstrndx":h[12],"shstrtab":list(table),
            "shstr_bytes":sha(b[table[4]:table[4]+table[5]]),"shnum":h[11],
            "cache_index":ss[b".note.nixos.ldcache"][0] if b".note.nixos.ldcache" in ss else None}
def compare():
    sym="png_access_version_number"
    fresh="private_png_version"
    mapping=w/"map"
    mapping.write_text(sym+" "+fresh+"\n")
    late={"build":["--build-resolution-cache"],"clear":["--clear-symbol-version",sym],"rename":["--rename-dynamic-symbols",mapping]}
    live=w/"live-name"
    run("cc","-O2",parent/"cached-source/live.c","-ldl","-o",live)
    for src in (pristine,cached):
        initial=inspect(src)
        raw=src.read_bytes()
        result[src.name]={"sha256":sha(raw),"reading":initial,"pixel":observe(src,first)}
        at,size=initial["pool"]
        pool=raw[at:at+size]
        st=initial["shstrtab"]
        for op,args in (("remove",["--remove-rpath"]),("shrink",["--allowed-rpath-prefixes",glibc,"--shrink-rpath"])):
            want=[] if op=="remove" else [[29,glibc]]
            for label,tool in late_tools.items():
                phase=w/"phase"
                phase_args=["--no-clobber-old-sections"] if label!="selected" else []
                run(tool,*phase_args,*args,"--output",phase,src)
                ph=inspect(phase)
                assert ph["program"]==ph["named"]==want
                baseline=phase.read_bytes()
                expect=baseline[at:at+size] if op=="shrink" else pool
                for action,extra in late.items():
                    if src==cached and action!="build": continue
                    dst=w/"late"
                    dst.write_bytes(b"destination sentinel")
                    r=run(tool,"--no-clobber-old-sections","--print-rpath","--print-needed",*args,*extra,"--output",dst,src,check=False)
                    rec=result["cases"].setdefault(src.name+"-"+op+"-"+action,{})[label]={
                        "status":r.returncode,"stdout":r.stdout.decode(),"stderr":r.stderr.decode().replace(str(w),"$WORK"),
                        "sha256":sha(dst.read_bytes()),"stage_pool":sha(expect),"original_pool":sha(pool)}
                    if r.returncode:
                        assert dst.read_bytes()==b"destination sentinel"
                        continue
                    assert r.stdout==original.encode()+b"\n"+needed
                    end=inspect(dst)
                    assert end["program"]==end["named"]==want
                    active=fresh if action=="rename" else sym
                    version=run(sys.executable,__file__,"--call",dst,active).stdout.decode().strip()
                    assert version=="10659" and active in end["symbols"]
                    if action=="rename": assert sym not in end["symbols"]
                    if action=="clear": assert end["symbols"][sym]==1 and initial["symbols"][sym]!=1
                    output_bytes=dst.read_bytes()
                    h,_,_=directory(raw); f,_,_=directory(output_bytes)
                    altered=[i for i in range(min(h[11],f[11])) if
                             raw[h[5]+i*h[10]:h[5]+(i+1)*h[10]]!=output_bytes[f[5]+i*f[10]:f[5]+(i+1)*f[10]]]
                    rec.update(end=end,pool_final=sha(output_bytes[at:at+size]),called=[active,version],live=observe(dst,system),
                               original_row_changes=altered,original_names_file=sha(output_bytes[st[4]:st[4]+st[5]]))
                    if st[3]:
                        probe=run(live,dst,str(st[3]),str(st[5]),check=False)
                        rec["old_names_runtime"]={"status":probe.returncode,"sha256":sha(probe.stdout)}
                    if src==cached and label in ("cpp","joined"):
                        directory_override=w/"private"
                        directory_override.mkdir(exist_ok=True)
                        link=directory_override/"libz.so.1"
                        link.symlink_to(alternate)
                        env["LD_LIBRARY_PATH"]=str(directory_override)
                        rec["private_present"]=observe(dst,alternate)
                        link.unlink()
                        rec["withdrawn"]=observe(dst,system)
                        del env["LD_LIBRARY_PATH"]
exec(compile(prep+"    compare()\n",str(parent/"nix.py"),"exec"),globals())
output.write_bytes(gzip.compress((json.dumps(result,indent=2,sort_keys=True)+"\n").encode(),mtime=0))
