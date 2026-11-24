"""Compare pristine Nix libpng and its upstream cache-bearing copy at original file windows."""
from pathlib import Path
import gzip, hashlib, json, os, re, runpy, struct, subprocess, sys, tempfile

old,current,cpp,out,root = map(lambda x: Path(x).resolve(),sys.argv[1:])
tools = dict(previous=old,candidate=current,upstream=cpp)
source = Path("/nix/store/6prhznz9mhn4021ag2wmx9vn8ssckin5-libpng-apng-1.6.59/lib/libpng16.so.16")
alternate = Path("/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1/lib/libz.so.1")
system = Path("/usr/lib/aarch64-linux-gnu/libz.so.1")
kit = root/"research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/cache-510192a2d"
notes = runpy.run_path(str(root/"editor/tests/resolution_note.py"))["NOTES"]
directory = runpy.run_path(str(root/"research/compact-editor/resolution-note/structure/replay.py"))["directory"]
env = {k:v for k,v in os.environ.items() if not k.startswith("LD_") and k!="PATCHELF_DEBUG"}
env["LC_ALL"]="C"
def run(*a,check=True,**extra):
    return subprocess.run(a,env=env|extra,capture_output=True,check=check)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def windows(src,dst,path):
    a,b = src.read_bytes(), dst.read_bytes()
    sec = directory(a)[2]
    result = {}
    for name in (".dynstr",".dynamic"):
        at,n = sec[name.encode()][2][4:6]
        x,y = a[at:at+n],b[at:at+n]
        result[name] = {"pos":at,"size":n,"original_sha256":sha(x),"emitted_sha256":sha(y),
                        "changed_bytes":sum(i!=j for i,j in zip(x,y))+len(x)-len(y)}
        if name == ".dynstr":
            pos = a.index(path.encode()+b"\0",at,at+n)
            result["path"] = {"pos":pos,"after_hex":b[pos:pos+len(path)+1].hex()}
    return result

data = {"editors":{k:sha(t.read_bytes()) for k,t in tools.items()},"source":str(source),
        "source_sha256":sha(source.read_bytes()),"cases":{}}
assert data["source_sha256"] == "50cbb5f61ae933e02f53fef3f5135171cda9b134c7074a6635acf537e94ffdbf"
with tempfile.TemporaryDirectory() as tmp:
    w = Path(tmp)
    pristine = w/"original.so"
    pristine.write_bytes(source.read_bytes())
    original = run(cpp,"--print-rpath",pristine).stdout.decode().strip()
    needed = run(cpp,"--print-needed",pristine).stdout
    libdir,glibc = original.split(":")
    first = Path(libdir)/"libz.so.1"
    data.update(runpath=original,needed=needed.decode().splitlines())
    (w/"notes.h").write_text(notes)
    reader = w/"reader"
    run("cc","-O2","-I",w,kit/"png-reader.c","-ldl","-o",reader)
    pixel = w/"pixel.png"
    pixel.write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                    "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    def observe(file,provider):
        p = run(reader,file,pixel,LD_DEBUG="bindings")
        lines = p.stdout.decode().splitlines()
        lib = Path(next(x[9:] for x in lines if x.startswith("provider ")))
        marker = "normal symbol "+chr(96)+"inflate'"
        hits = [x.split(" [0] to ")[1].split(" [0]:")[0] for x in p.stderr.decode().splitlines()
                if ("binding file "+str(file)+" [0] to ") in x and marker in x]
        assert len(hits)==1 and Path(hits[0]).samefile(provider) and lib.samefile(provider) and "pixel 112233ff" in lines
        cache = [bytes.fromhex(x[6:]) for x in lines if x.startswith("cache ")]
        raw = file.read_bytes()
        s = directory(raw)[2].get(b".note.nixos.ldcache")
        if s:
            at = s[2][4]
            _,n,tag = struct.unpack_from("<III",raw,at)
            assert tag==0x63a86cb6 and cache==[raw[at+20:at+20+n]]
        else:
            assert not cache
        return {"version":next(x[5:] for x in lines if x.startswith("zlib ")),"inflate":str(Path(hits[0]).resolve()),
                "pixel":"112233ff","cache":[s.decode().split("\0") for s in cache]}
    data["pristine"]=observe(pristine,first)
    cached=w/"cached.so"
    run(cpp,"--build-resolution-cache","--output",cached,pristine)
    data["canonical_cached"]=observe(cached,first)|{"sha256":sha(cached.read_bytes())}
    assert data["canonical_cached"]["cache"]
    requests={"identity":["--shrink-rpath"],"shrink":["--allowed-rpath-prefixes",glibc,"--shrink-rpath"],
              "remove":["--remove-rpath"]}
    for state,src in (("pristine",pristine),("cached",cached)):
        for op,argv in requests.items():
            for replace in (False,True):
                if replace and (op=="identity" or state=="cached"):
                    continue
                for keep in (False,True):
                    key="-".join((state,op,"replace" if replace else "path","flagged" if keep else "bare"))
                    path=original if op=="identity" else glibc if op=="shrink" else ""
                    args=(["--no-clobber-old-sections"] if keep else [])+["--print-rpath","--print-needed"]+argv
                    if replace:
                        args.extend(["--replace-needed","libz.so.1",str(alternate)])
                    results=data["cases"][key]={"argv":args}
                    for label,tool in tools.items():
                        dst=w/"edited.so"
                        dst.write_bytes(b"destination sentinel")
                        p=run(tool,*args,"--output",dst,src,check=False)
                        row=results[label]={"status":p.returncode,"stdout":p.stdout.decode(),"stderr":p.stderr.decode().replace(tmp,"$WORK"),
                                            "sha256":sha(dst.read_bytes())}
                        if p.returncode:
                            assert dst.read_bytes()==b"destination sentinel"
                            continue
                        assert p.stdout==original.encode()+b"\n"+needed
                        assert run(tool,"--print-rpath",dst).stdout==path.encode()+b"\n"
                        deps=run(tool,"--print-needed",dst).stdout.decode().splitlines()
                        assert deps==[str(alternate) if replace and x=="libz.so.1" else x for x in data["needed"]]
                        provider=alternate if replace else first if op=="identity" else system
                        row.update(path=path,needed=deps,windows=windows(src,dst,original),live=observe(dst,provider))
                        if state=="cached":
                            assert bool(row["live"]["cache"])==(op=="identity")
                        if state=="cached" and op=="shrink":
                            row["rebuild"]={}
                            for builder,cmd in tools.items():
                                rebuilt=w/"rebuilt.so"
                                rebuilt.write_bytes(b"destination sentinel")
                                p=run(cmd,"--build-resolution-cache","--output",rebuilt,dst,check=False)
                                record={"status":p.returncode,"stderr":p.stderr.decode().replace(tmp,"$WORK")}
                                if p.returncode:
                                    assert rebuilt.read_bytes()==b"destination sentinel"
                                else:
                                    record.update(observe(rebuilt,provider))
                                    assert record["cache"]
                                row["rebuild"][builder]=record
    assert pristine.read_bytes()==source.read_bytes()
out.write_bytes(gzip.compress((json.dumps(data,indent=2,sort_keys=True)+"\n").encode(),mtime=0))
