"""Rebuild the cache on a GNU DSO with a dormant section name at sh_addr zero."""
from pathlib import Path
import ctypes, gzip, hashlib, json, os, struct, subprocess, sys, tempfile

if sys.argv[1]=="--call":
    d=ctypes.CDLL(sys.argv[2])
    print(d.probe(),d.observation())
    sys.exit()
root,prior,reuse,receipt=(Path(s).resolve() for s in sys.argv[1:])
sys.path.insert(0,str(root/"editor/tests"))
from comparison import sections
from interpreter import address_of_object
def sha(b):
    return hashlib.sha256(b).hexdigest()
data={"tools":{k:sha(f.read_bytes()) for k,f in (("prior",prior),("reuse",reuse))},"cases":{}}
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp)
    def run(*args,source=None,check=True):
        return subprocess.run(args,cwd=w,input=source,check=check,capture_output=True)
    (w/"one").mkdir()
    run("cc","-fuse-ld=bfd","-fPIC","-shared","-nostdlib","-Wl,-soname,libreader.so","-x","c","-","-o","one/libreader.so",
        source=b"int leaf(void) { return 37; }\n")
    run("cc","-fuse-ld=bfd","-fPIC","-shared","-nostdlib","-Wl,--hash-style=gnu,--build-id=sha1","-Wl,-rpath,$ORIGIN/one:$ORIGIN/two",
        "-x","c","-","-x","none","-Lone","-lreader","-o","linker.so",
        source=b"char header_byte; extern int leaf(void); int probe(void) { return leaf(); } int observation(void) { return header_byte; }\n")
    run(prior,"--build-resolution-cache","--output","cache.so","linker.so")
    run(prior,"--set-rpath","$ORIGIN/one","--output","erased.so","cache.so")
    plain=w/"erased.so"
    def observe(f):
        b=f.read_bytes()
        off,stride,ss=sections(b)
        idx,=struct.unpack_from("<H",b,62)
        labels=ss[idx]
        return {"sha256":sha(b),"bytes":len(b),"e_shoff":off,"shstrndx":idx,"shstr_offset":labels[4],"shstr_va":labels[3],
                "shstr_size":labels[5],"header_low":b[40],"calls":run(sys.executable,__file__,"--call",f).stdout.decode().strip()}
    reference=observe(plain)
    data["plain_source"]=reference
    def compare(name,f):
        rows=data["cases"][name]={"input":observe(f)}
        for label,tool in (("prior",prior),("reuse",reuse)):
            dst=w/"out.so"
            dst.write_bytes(b"sentinel")
            p=run(tool,"--build-resolution-cache","--output",dst,f,check=False)
            if p.returncode:
                assert dst.read_bytes()==b"sentinel" and b"cache metadata has another reader" in p.stderr
                rows[label]={"status":p.returncode,"stderr":p.stderr.decode()}
            else:
                rows[label]={"status":0}|observe(dst)
                assert ".note.nixos.ldcache" in run("readelf","-WS",dst).stdout.decode()
        return rows
    both=compare("no_header_object",plain)
    assert both["reuse"]["status"]==both["prior"]["status"]==0 and both["reuse"]["e_shoff"]!=both["prior"]["e_shoff"]
    src=plain.read_bytes()
    orig,stride,ss=sections(src)
    for case,low in (("prior_only",both["prior"]["header_low"]),("reuse_only",both["reuse"]["header_low"]),("neither",120)):
        # Relocate the complete, non-allocated section directory to an aligned trailer,
        # keeping all live rows. The one-byte declared object follows the ELF header.
        at=(len(src)+255-low)//256*256+low
        b=bytearray(src+bytes(at-len(src))+src[orig:orig+stride*len(ss)])
        struct.pack_into("<Q",b,40,at)
        variant=w/(case+".so")
        variant.write_bytes(address_of_object(b,b"header_byte",40,sections))
        rows=compare(case,variant)
        assert rows["input"]["calls"]==f"37 {low}"
        for k,v in (("prior",case=="prior_only"),("reuse",case=="reuse_only")):
            assert (rows[k]["status"]==0)==v
            if v: assert rows[k]["calls"]==rows["input"]["calls"]
receipt.write_bytes(gzip.compress((json.dumps(data,indent=2,sort_keys=True)+"\n").encode(),mtime=0))
