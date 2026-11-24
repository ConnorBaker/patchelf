"""Different section-name and kind/link-based choices at the ordinary CLI."""
import subprocess

def exercise(pkg, original, tool, probe):
    src = original.with_name("other-section.so")
    b = bytearray(original.read_bytes())
    _, sections = pkg.sections(b)
    p = sections[".shstrtab"][4]+sections[".dynamic"][0]
    assert b[p:p+9] == b".dynamic\0"
    b[p+1] = ord("X")
    src.write_bytes(b)
    prediction = src.with_name("prediction.so")
    assert probe(src,pkg.NEW,prediction) == "qualified"
    for needed in (False,True):
        for printed in (False,True):
            out = src.with_name("written.so")
            out.write_bytes(b"sentinel")
            flags = (["--print-needed"] if needed else [])+(["--print-rpath"] if printed else [])
            r = subprocess.run([tool,*flags,"--set-rpath",pkg.NEW,"--output",out,src],capture_output=True)
            assert r.stdout == ((pkg.OLD+"\n").encode() if printed else b"")
            if needed:
                assert r.returncode == 1 and b"cannot find section '.dynamic'" in r.stderr and out.read_bytes() == b"sentinel"
            else:
                assert (r.returncode,r.stderr) == (0,b"") and out.read_bytes() == prediction.read_bytes()
                assert pkg.guest(out) == (29,36)
    print("Renamed .dynamic qualified; SET and print-rpath published; print-needed refused before writing",flush=True)
