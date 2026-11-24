"""Exercise pinned historical package controls and a flagged rename on installed Nix zlib."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def digest(data):
    return hashlib.sha256(data).hexdigest()


here = Path(__file__).resolve().parent
previous, selected, upstream, scanner, receipt = (Path(x).resolve() for x in sys.argv[1:])
tools = dict(previous=previous,candidate=selected,upstream=upstream)
pins = [digest(p.read_bytes()) for p in tools.values()]
assert pins == ["c6b73ae407e7af7e0b5e48e46ae085f846f1fb4bfb60b65a7a06cbd8a3ccf1b3",
                "c0cd89c792a3bcf487f6bdab3e6fd0c58be0b665003da4a8d60d67095d7d604a",
                "16472cf314b09a0c4851cbea29480702b9dd5a9da3ea649908ec2f08d4949137"]
env = {k:v for k,v in os.environ.items() if not k.startswith("LD_") and k != "PATCHELF_DEBUG"}
env.update(LC_ALL="C", LD_BIND_NOW="1")


def run(*args, check=True):
    return subprocess.run(args,env=env,capture_output=True,check=check)


def reference_source(name, expected):
    path = here.parent/name
    assert digest(path.read_bytes()) == expected
    return path, path.read_text()


def replay(path, source, args, out):
    saved = sys.argv
    try:
        sys.argv = list(map(str,[path,*args,out]))
        exec(compile(source,str(path),"exec"),{"__name__":"__main__", "__file__":str(path)})
        return json.loads(gzip.decompress(out.read_bytes()))
    finally:
        sys.argv = saved


with TemporaryDirectory() as tmp:
    work = Path(tmp)
    path, source = reference_source("header-893699da6/nix.py","8bdefd7d33428e1978f688ed2e500bcf057863f51984831acf9fa69d322ffa1a")
    source, count = re.subn(r"new_pins = \[.*?\]\n", "new_pins = "+repr(pins)+"\n", source, count=1, flags=re.S)
    assert count == 1
    data = replay(path,source,[*tools.values(),scanner],work/"primary.gz")
    assert all(group["previous"] == group["candidate"] for group in data["debug"]["commands"].values())

    path, source = reference_source("cache-510192a2d/reader.py","c542fc9bee0e688f921d070dd8a8f02fac87d281c8c84e20cb162715637195eb")
    source, count = re.subn(r'list\(data\["editors"\].values\(\)\) == \[.*?\]\n',
                            'list(data["editors"].values()) == '+repr(pins)+'\n',source,count=1,flags=re.S)
    assert count == 1
    # Both compared Lean releases now accept the original and rebuilt flagged cache.
    source = source.replace('if label == "previous":','if p.returncode:').replace('*([] if label == "previous" else [keep])','keep')
    cache = replay(path,source,tools.values(),work/"cache.gz")
    assert all(s["first_publication"] == "flagged" for cases in cache["runs"].values() for s in cases.values())
    data["cache"] = cache

    original = Path(data["store"])/"lib/libz.so.1"
    src = work/"original.so"
    src.write_bytes(original.read_bytes())
    assert digest(src.read_bytes()) == data["source_zlib"]
    rows = run("readelf","-WS",src).stdout.decode()
    match = re.search(r"\]\s+\.dynstr\s+STRTAB\s+\S+\s+([0-9a-f]+)\s+([0-9a-f]+)", rows)
    pos, length = (int(x,16) for x in match.groups())
    pool = src.read_bytes()[pos:pos+length]
    fresh = "private_package_compress2"
    mapping = work/"rename.txt"
    mapping.write_text("compress2 "+fresh+"\n")
    bindir = work/"package"
    libdir = bindir/"lib"
    libdir.mkdir(parents=True)
    library = libdir/"libz.so.1"
    archive = data["rename"] = {"old_dynstr":[pos,length],"old_dynstr_sha256":digest(pool),"cases":{}}

    def link(name, symbol):
        exe = bindir/name
        run("cc","-O2","-DCOMPRESS="+symbol,here/"call.c","-L"+str(libdir),"-l:libz.so.1",
            "-Wl,-rpath,$ORIGIN/lib","-ldl","-o",exe)
        return exe

    def call(exe, missing=None):
        p = run(exe,check=False)
        if missing:
            assert p.returncode != 0 and missing.encode() in p.stderr and not p.stdout
            return {"status":p.returncode,"missing":missing}
        provider, version, compressed = p.stdout.split(b"\n",2)
        assert p.returncode == 0 and Path(os.fsdecode(provider)).samefile(library) and version == b"1.3.1"
        assert digest(compressed) == data["strip"]["source_use"]["compressed_sha256"]
        return {"version":version.decode(),"provider":"$PACKAGE/lib/libz.so.1","compressed_sha256":digest(compressed)}

    library.write_bytes(src.read_bytes())
    existing = link("old-client","compress2")
    archive["pristine"] = call(existing)
    for label,tool in tools.items():
        cases = archive["cases"][label] = {}
        for mode,options in (("bare",[]),("keep",["--no-clobber-old-sections"])):
            library.write_bytes(b"destination sentinel")
            p = run(tool,*options,"--rename-dynamic-symbols",mapping,"--output",library,src,check=False)
            row = cases[mode] = {"status":p.returncode,"stderr":p.stderr.decode(),"elf_sha256":digest(library.read_bytes())}
            assert not p.stdout
            if label == "previous" and mode == "keep":
                assert p.returncode == 1 and library.read_bytes() == b"destination sentinel"
                continue
            assert p.returncode == 0
            after = library.read_bytes()
            row["original_pool_retained"] = after[pos:pos+length] == pool
            if mode == "keep":
                assert row["original_pool_retained"]
            changed = link("new-client",fresh)
            row["new_on_new"] = call(changed)
            row["old_on_new"] = call(existing,"compress2")
            library.write_bytes(src.read_bytes())
            row["new_on_original"] = call(changed,fresh)
    assert digest(src.read_bytes()) == data["source_zlib"]

receipt.write_bytes(gzip.compress((json.dumps(data,indent=2,sort_keys=True)+"\n").encode(),mtime=0))
