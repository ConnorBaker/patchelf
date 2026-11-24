"""Compare both candidates to the original 16 observations, then exercise later command phases."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
selected,first,final,upstream,target,root=(Path(s).resolve() for s in sys.argv[1:])
previous=json.loads(gzip.decompress((here/"nix.json.gz").read_bytes()))
tools=dict(selected=selected,first=first,final=final,upstream=upstream)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def run(*args,**env):
    return subprocess.run(args,env=clean|env,capture_output=True,check=True)
clean={k:v for k,v in os.environ.items() if not k.startswith("LD_") and k!="PATCHELF_DEBUG"}
clean["LC_ALL"]="C"
hashes={k:sha(p.read_bytes()) for k,p in tools.items()}
compared = (
    (previous["editors"]["previous"], previous["editors"]["candidate"],
     "750562f5d25d4a9bfba0a190ba26c7dbf5d18fbd26766b9b76fc90bee644f1ee"),
    ("889928b7118bd979ba1380d97d3a203014d5bae4c8ca3eba469bf2a75adaf10b",
     "750562f5d25d4a9bfba0a190ba26c7dbf5d18fbd26766b9b76fc90bee644f1ee",
     "dd088e7dedeb39c9cf2fbc8c78365bb9f438290ab53d49486cbf90f473c9d90e"),
)
assert (hashes["selected"],hashes["first"],hashes["final"]) in compared
assert hashes["upstream"] == previous["editors"]["upstream"]
data={"editors":hashes,"earlier_receipt_sha256":sha((here/"nix.json.gz").read_bytes()),"cases":{},"late":{}}

with TemporaryDirectory() as tmp:
    work=Path(tmp)
    for label in ("first","final"):
        receipt=work/"full.gz"
        run(sys.executable,here/"nix.py",selected,tools[label],upstream,receipt,root)
        replay=json.loads(gzip.decompress(receipt.read_bytes()))
        assert replay["cases"]==previous["cases"]
        assert replay["pristine"]==previous["pristine"] and replay["canonical_cached"]==previous["canonical_cached"]
        data["cases"][label]={k:v["candidate"]["sha256"] for k,v in replay["cases"].items()}

    kit=root/"research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix/cache-510192a2d"
    (work/"notes.h").write_text(runpy.run_path(str(root/"editor/tests/resolution_note.py"))["NOTES"])
    reader=work/"reader"
    run("cc","-O2","-I",work,kit/"png-reader.c","-ldl","-o",reader)
    pixel=work/"pixel.png"
    pixel.write_bytes(bytes.fromhex("89504e470d0a1a0a0000000d49484452000000010000000108060000001f15c489"
                                   "0000000d49444154789c63105432fe0f000214016604e0de7f0000000049454e44ae426082"))
    src=work/"pristine.so"
    src.write_bytes(Path(previous["source"]).read_bytes())
    assert sha(src.read_bytes())==previous["source_sha256"]
    directory=runpy.run_path(str(root/"research/compact-editor/resolution-note/structure/replay.py"))["directory"]
    offset,size=directory(src.read_bytes())[2][b".dynstr"][2][4:6]
    old=src.read_bytes()[offset:offset+size]
    alt=Path("/nix/store/046lzpf3pxmv5mmvmlkf9vpcpqp0kmnm-zlib-1.3.1/lib/libz.so.1")
    original=Path(previous["runpath"].split(":")[0])/"libz.so.1"
    request={"replace":["--replace-needed","libz.so.1",str(alt)],"cache":["--build-resolution-cache"]}
    for kind,args in request.items():
        results=data["late"][kind]={}
        for label,tool in tools.items():
            dst=work/"out.so"
            p=run(tool,"--no-clobber-old-sections","--shrink-rpath","--print-rpath","--print-needed",*args,"--output",dst,src)
            assert p.stdout.decode().splitlines()==[previous["runpath"],*previous["needed"]]
            assert run(tool,"--print-rpath",dst).stdout.decode().strip()==previous["runpath"]
            want=[str(alt) if n=="libz.so.1" and kind=="replace" else n for n in previous["needed"]]
            assert run(tool,"--print-needed",dst).stdout.decode().splitlines()==want
            expected=alt if kind=="replace" else original
            probe=run(reader,dst,pixel,LD_DEBUG="bindings")
            lines=probe.stdout.decode().splitlines()
            provider=Path(next(s[9:] for s in lines if s.startswith("provider ")))
            mark="normal symbol "+chr(96)+"inflate'"
            binds=[s.split(" [0] to ")[1].split(" [0]:")[0] for s in probe.stderr.decode().splitlines()
                   if ("binding file "+str(dst)+" [0] to ") in s and mark in s]
            assert len(binds)==1 and Path(binds[0]).samefile(expected) and provider.samefile(expected) and "pixel 112233ff" in lines
            mapped=[s[6:] for s in lines if s.startswith("cache ")]
            assert bool(mapped)==(kind=="cache")
            assert sha(dst.read_bytes())!=previous["source_sha256"]
            results[label]={"status":p.returncode,"stdout":p.stdout.decode(),"stderr":p.stderr.decode(),"elf_sha256":sha(dst.read_bytes()),
                            "needed":want,"path":previous["runpath"],"inflate":str(expected),"mapped_cache_hex":mapped,
                            "pixel":"112233ff","original_pool_retained":dst.read_bytes()[offset:offset+size]==old}
        assert results["selected"]==results["first"]==results["final"]
target.write_bytes(gzip.compress((json.dumps(data,indent=2,sort_keys=True)+"\n").encode(),mtime=0))
