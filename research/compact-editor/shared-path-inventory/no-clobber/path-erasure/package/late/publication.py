"""Compare selected SHRINK + BUILD publication modes on the cache-bearing Nix libpng."""
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
root = here.parents[6]
native = root/"editor/.lake/build/bin/patchelf"
cpp = Path(sys.argv[1])
baseline = "cc60f45325302c0ed0c44a917b5fedea896deafa23f7fc944b2f2238095236dd"
product = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"

def publications():
    assert sha(native.read_bytes()) == product and sha(cached.read_bytes()) == baseline
    flags = ["--no-clobber-old-sections","--allowed-rpath-prefixes",glibc,"--shrink-rpath","--build-resolution-cache"]
    before = data["canonical_cached"]["cache"]
    entries, = before
    assert entries[-2:] == ["",""] and len(entries[:-2]) == 8
    retained = [(key,file) for key,file in zip(entries[:-2:2],entries[1:-2:2]) if key != "libz.so.1"]
    assert len(retained) == 3
    print("editor", product, "cache builder", sha(cpp.read_bytes()), "cached input", baseline)
    print("flags", json.dumps(flags), "old path", original)
    outputs = set()
    for explicit in (False, True):
        for printing in (False, True):
            src, dest = w/"input.so", w/"output.so"
            src.write_bytes(cached.read_bytes())
            dest.write_bytes(b"preexisting destination")
            args = ["--output",dest,src] if explicit else [src]
            p = run(native,*(["--print-rpath"] if printing else []),*flags,*args)
            assert p.stderr == b"" and p.stdout == ((original+"\n").encode() if printing else b"")
            published = dest if explicit else src
            assert (sha(src.read_bytes()) == baseline) == explicit
            if not explicit:
                assert dest.read_bytes() == b"preexisting destination"
            assert run(native,"--print-rpath",published).stdout == (glibc+"\n").encode()
            observed = observe(published,system)
            descriptor, = observed["cache"]
            assert descriptor[-2:] == ["",""] and set(descriptor[:-2:2]) == {"libm.so.6","libc.so.6","ld-linux-aarch64.so.1"}
            assert list(zip(descriptor[:-2:2],descriptor[1:-2:2])) == retained
            contents = published.read_bytes()
            digest = sha(contents)
            outputs.add(contents)
            print("output" if explicit else "in-place", "print" if printing else "quiet", p.returncode, digest,
                  sha("\0".join(descriptor).encode()), observed["pixel"], observed["inflate"])
    assert len(outputs) == 1

# Share precisely the preparation and observer used by the historical late/replay.py.
prep = here.parent/"nix.py"
source = prep.read_text().split("    requests=",1)[0]
sys.argv = [str(prep),str(native),str(native),str(cpp),str(here),str(root)]
exec(compile(source+"    publications()\n", str(prep), "exec"), globals())
