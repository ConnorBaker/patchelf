"""Read package output through fixed old offsets, old addresses, section indices, and a fresh PNG caller."""
import gzip, hashlib, json, os, runpy, struct, subprocess, sys, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
root,baseline,upstream,waive,reuse,receipt=(Path(x).resolve() for x in sys.argv[1:])
source=Path("/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16")
system=Path("/usr/lib/aarch64-linux-gnu/libz.so.1")
cache_name=b".note.nixos.ldcache"
notes=runpy.run_path(str(root/"editor/tests/resolution_note.py"))["NOTES"]
env={k:v for k,v in os.environ.items() if not k.startswith("LD_") and k!="PATCHELF_DEBUG"}
env["LC_ALL"]="C"
def run(*args,check=True,**extra):
    return subprocess.run(args,env=env|extra,check=check,capture_output=True)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def tables(b):
    h=struct.unpack_from("<HHIQQQIHHHHHH",b,16)
    ps=[struct.unpack_from("<II6Q",b,h[4]+i*h[8]) for i in range(h[9])]
    ss=[struct.unpack_from("<IIQQQQIIQQ",b,h[5]+i*h[10]) for i in range(h[11])]
    n=ss[h[12]]
    pool=b[n[4]:n[4]+n[5]]
    labels=[pool[s[0]:].split(b"\0",1)[0].decode() for s in ss]
    return h,ps,ss,labels,pool
tools={"baseline":baseline,"upstream":upstream,"waive":waive,"reuse":reuse}
data={"tools":{k:sha(p.read_bytes()) for k,p in tools.items()},"states":{},"rebuild":{}}
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp)
    original=w/"pristine"
    original.write_bytes(source.read_bytes())
    glibc=run(upstream,"--print-rpath",original).stdout.decode().strip().split(":")[1]
    (w/"notes.h").write_text(notes)
    reader=w/"pixel-reader"
    live=w/"live"
    kit=root/"research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/cache-510192a2d"
    run("cc","-O2","-I",w,kit/"png-reader.c","-ldl","-o",reader)
    run("cc","-O2",here/"live.c","-ldl","-o",live)
    pixel=w/"pixel.png"
    pixel.write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                   "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    cached=w/"cached"
    erased=w/"erased"
    cpp_erased=w/"cpp-erased"
    run(upstream,"--build-resolution-cache","--output",cached,original)
    for tool,dst in ((baseline,erased),(upstream,cpp_erased)):
        run(tool,"--allowed-rpath-prefixes",glibc,"--shrink-rpath","--output",dst,cached)
    raw=erased.read_bytes()
    assert sha(raw)=="78a620b1125585b6a38b12e146f144c2440f4146afdc5ffe5548d0bb668f0962"
    a,_,oldrows,oldlabels,oldpool=tables(raw)
    i=a[12]
    old=oldrows[i]
    def observed(file):
        b=file.read_bytes()
        h,ps,rows,labels,pool=tables(b)
        names=rows[h[12]]
        def mapping(address,length):
            return [{"index":j,"flags":p[1],"load_file":p[2],"load_va":p[3],"load_filesz":p[5],
                     "file_at_va":p[2]+address-p[3]} for j,p in enumerate(ps)
                    if p[0]==1 and p[3]<=address and address+length<=p[3]+p[5]]
        def memory(address,length):
            p=run(live,file,str(address),str(length),check=False)
            return {"status":p.returncode,"sha256":sha(p.stdout) if p.returncode==0 else None}
        client=run(reader,file,pixel,LD_DEBUG="bindings")
        lines=client.stdout.decode().splitlines()
        mark="normal symbol "+chr(96)+"inflate'"
        hits=[s.split(" [0] to ")[1].split(" [0]:")[0] for s in client.stderr.decode().splitlines()
              if "binding file "+str(file)+" [0] to " in s and mark in s]
        assert len(hits)==1 and "pixel 112233ff" in lines
        desc=[bytes.fromhex(s[6:]) for s in lines if s.startswith("cache ")]
        cache=next((s for j,s in enumerate(rows) if labels[j]==cache_name.decode()),None)
        if cache:
            at=cache[4]
            n,z,tag=struct.unpack_from("<III",b,at)
            assert n==6 and tag==0x63a86cb6 and desc==[b[at+20:at+20+z]]
        else:
            assert not desc
        return {"sha256":sha(b),"shoff":h[5],"shnum":h[11],"shstrndx":h[12],"names_flags":names[2],
                "names_va":names[3],"names_file":names[4],"names_size":names[5],"names_sha256":sha(pool),
                "mapped_active_names":mapping(names[3],names[5]) if names[3] else [],
                "live_active_names":memory(names[3],names[5]) if names[3] else None,
                "old_file_sha256":sha(b[old[4]:old[4]+old[5]]),"live_old_names":memory(old[3],old[5]),
                "old_index_names":labels[i] if i<len(labels) else None,
                "changed_old_rows":[j for j,(x,y) in enumerate(zip(oldrows,rows)) if x!=y],
                "retained_old_row_count":sum(x==y for x,y in zip(oldrows,rows)),
                "cache_spellings":[j for j in range(len(pool)) if pool.startswith(cache_name+b"\0",j)],
                "active_cache":None if cache is None else {"index":labels.index(cache_name.decode()),"name_offset":cache[0]},
                "cache_descriptors":[q.decode().split("\0") for q in desc],
                "inflate":str(Path(hits[0]).resolve()),"pixel":"112233ff"}
    for file in (original,cached,erased,cpp_erased):
        data["states"][file.name]=observed(file)
    for label,tool in tools.items():
        dst=w/"rebuilt"
        dst.write_bytes(b"destination sentinel")
        p=run(tool,"--build-resolution-cache","--output",dst,erased,check=False)
        r=data["rebuild"][label]={"status":p.returncode,"stderr":p.stderr.decode().replace(tmp,"$WORK")}
        if label=="baseline":
            assert p.returncode==1 and "unsupported cache section directory" in r["stderr"] and dst.read_bytes()==b"destination sentinel"
        else:
            assert p.returncode==0
            r.update(observed(dst))
            assert Path(r["inflate"]).samefile(system) and len(r["cache_descriptors"])==1
    alternative=data["rebuild"]["reuse"]
    assert alternative["retained_old_row_count"]==len(oldrows) and alternative["shstrndx"]==i
    assert alternative["names_sha256"]==alternative["old_file_sha256"]==alternative["live_old_names"]["sha256"]==sha(oldpool)
    data["first_build"]={}
    for label,tool in (("baseline",baseline),("reuse",reuse)):
        dst=w/"first.so"
        run(tool,"--build-resolution-cache","--output",dst,original)
        data["first_build"][label]=observed(dst)
    assert data["first_build"]["baseline"]==data["first_build"]["reuse"]
    double=w/"second-erase"
    moved=w/"second-upstream"
    run(upstream,"--build-resolution-cache","--output",moved,erased)
    run(baseline,"--set-rpath","/usr/lib/aarch64-linux-gnu","--output",double,moved)
    data["renumbered"]={}
    for src in (cpp_erased,double):
        changed=w/"new.so"
        run(reuse,"--build-resolution-cache","--output",changed,src)
        orig_info=observed(src)
        result=observed(changed)
        h,ps,ss,labels,names=tables(src.read_bytes())
        count=len(ss)
        assert tables(changed.read_bytes())[2][:count]==ss
        assert result["shstrndx"]==orig_info["shstrndx"] and result["names_file"]==orig_info["names_file"]
        assert result["live_active_names"]["sha256"]==sha(names)==result["names_sha256"]
        assert result["active_cache"]["name_offset"] in orig_info["cache_spellings"] and result["cache_descriptors"]
        assert Path(result["inflate"]).samefile(system)
        data["renumbered"][src.name]={"before":orig_info,"after":result,"identical_original_rows":count}
    data["dormant_controls"]={}
    reference=double.read_bytes()
    h,ps,ss,labels,pool=tables(reference)
    names=ss[h[12]]
    offsets=[i for i in range(len(pool)) if pool.startswith(cache_name+b"\0",i)]
    assert offsets==[253,273]
    outside=max(row[3]+row[6] for row in ps if row[0]==1)+0x10000
    for form in ("duplicate","suffix","absent"):
        for address,va in (("mapped",names[3]),("unbacked",outside),("zero",0)):
            raw_control=bytearray(reference)
            if form=="suffix":
                # Join two dormant names. The second occurrence is a proper suffix
                # of a longer terminated string. Every live sh_name still resolves.
                raw_control[names[4]+offsets[1]-1]=ord("+")
            if form=="absent":
                for pos in offsets:
                    raw_control[names[4]+pos]=ord("_")
            struct.pack_into("<Q",raw_control,h[5]+h[12]*h[10]+16,va)
            ctrl=w/"control.so"
            ctrl.write_bytes(raw_control)
            assert tables(raw_control)[3]==labels
            before=observed(ctrl)
            state=data["dormant_controls"][form+"-"+address]={"before":before}
            for label,tool in (("baseline",baseline),("waive",waive),("reuse",reuse)):
                dst=w/"control-out.so"
                dst.write_bytes(b"sentinel")
                r=run(tool,"--build-resolution-cache","--output",dst,ctrl,check=False)
                got=state[label]={"status":r.returncode,"stderr":r.stderr.decode().replace(tmp,"$WORK")}
                if r.returncode:
                    assert dst.read_bytes()==b"sentinel" and "unsupported cache section directory" in got["stderr"]
                    continue
                got.update(observed(dst))
                assert Path(got["inflate"]).samefile(system) and got["cache_descriptors"]
                if label=="reuse" and va and form!="absent":
                    assert tables(dst.read_bytes())[2][:len(ss)]==tables(raw_control)[2]
                    assert got["active_cache"]["name_offset"]==(273 if form=="suffix" else 253)
                    assert got["names_sha256"]==before["names_sha256"]
            assert (state["reuse"]["status"]==0)==(address=="zero" or form!="absent")
            assert (state["baseline"]["status"]==0)==(address=="zero")
            assert state["waive"]["status"]==0
receipt.write_bytes(gzip.compress((json.dumps(data,sort_keys=True,indent=2)+"\n").encode(),mtime=0))
