"""Replay the selected public version-word and independent storage controls on AArch64."""
import hashlib
from pathlib import Path
import resource
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PAIR = runpy.run_path(str(HERE.parents[4] / "research/denotation/package-binding/version-index.py"))
CANARY = b"original output sentinel"
ORIGINAL = "4fe9c8c8dddbb3b6b9d321d2804f3d000a69395071697d67f65d654077831360"
DISJOINT = "30369c0f08c180e9955d44f7acc7f9d486f4ab7e28e188bd25ed07f2665bda12"
OVERLAP = "97d36252ee0b31537fd68d19b9a3bb5432aa26461e1dae498d52cb0c704c4c37"

def edit(tool, src, out, *flags):
    out.write_bytes(CANARY)
    call = subprocess.run([tool, *flags, "--set-rpath", "$ORIGIN/new", "--output", out, src], capture_output=True)
    if call.returncode:
        assert out.read_bytes() == CANARY
    else:
        assert subprocess.check_output([tool, "--print-rpath", out]) == b"$ORIGIN/new\n"
    return call.returncode

def calls(src):
    code = "import ctypes,sys; h=ctypes.CDLL(sys.argv[1]); print(h.answer(),h.second_need())"
    result = subprocess.run([sys.executable, "-c", code, src], capture_output=True)
    return result.stdout.strip() if result.returncode == 0 else None

def original_case(w, baseline, tool):
    with tarfile.open(HERE.parent / "recorded-files.tar.gz") as files:
        data = files.extractfile("source.so").read()
        assert hashlib.sha256(data).hexdigest() == ORIGINAL
        (w / "new").mkdir()
        (w / "new/libhiapi.so").write_bytes(files.extractfile("new/libhiapi.so").read())
    (w / "old").symlink_to("new", target_is_directory=True)
    source = w / "source.so"
    source.write_bytes(data)
    mutant = w / "source-slot.so"
    b = bytearray(data)
    assert b[770:772] == b"\3\0"
    b[770] = 2
    mutant.write_bytes(b)
    assert calls(source) == b"35 99" and calls(mutant) == b"88 99"
    for pos in [767,772]:  # STN_UNDEF and the visible definition of second_need.
        b = bytearray(data)
        b[pos] ^= 1
        (w / f"byte-{pos}.so").write_bytes(b)
    # The two pinned historical originals use indices 15 and 4 in this requester's VERNEED.
    b = bytearray(data)
    for off, val in [(798,15),(814,4)]:
        struct.pack_into("<H", b, off, val)
    b[766:776] = b[65180:65190]
    disjoint, alias = w / "disjoint.so", w / "overlap.so"
    disjoint.write_bytes(b)
    struct.pack_into("<Q", b, 65400, 130716)
    alias.write_bytes(b)
    assert [hashlib.sha256(p.read_bytes()).hexdigest() for p in [disjoint,alias]] == [DISJOINT,OVERLAP]
    assert calls(disjoint) == calls(alias) == b"35 99"
    expected, out = w / "expected.so", w / "out.so"
    assert not edit(baseline, alias, out) and calls(out) != b"35 99"
    assert not edit(baseline, disjoint, expected)
    for src in [disjoint,alias]:
        assert not edit(tool, src, out) and out.read_bytes() == expected.read_bytes() and calls(out) == b"35 99"
        assert not edit(tool, out, w / "repeat.so") and out.read_bytes() == (w / "repeat.so").read_bytes()
    for src in [disjoint,alias]:
        assert not edit(baseline, src, expected, "--force-rpath") and not edit(tool, src, out, "--force-rpath")
        assert out.read_bytes() == expected.read_bytes() and calls(out) == b"35 99"
    assert not edit(tool, alias, out)
    (w / "new/libbyapi.so").symlink_to("libhiapi.so")
    renamed = w / "rename.so"
    chosen = subprocess.check_output([tool,"--print-needed","--replace-needed","libhiapi.so","libbyapi.so","--output",renamed,out])
    assert chosen == b"libhiapi.so\n" and subprocess.check_output([tool,"--print-needed",renamed]) == b"libbyapi.so\n"
    assert calls(renamed) == b"35 99"
    for kind in ["missing-section","unused-different"]:
        wrong = bytearray(alias.read_bytes())
        if kind == "missing-section":
            struct.pack_into("<I", wrong, 66968+4, 1)
        else:
            wrong[766] ^= 1
        src = w / (kind + ".so")
        src.write_bytes(wrong)
        assert calls(src) == b"35 99" and edit(tool,src,out)
        assert not edit(tool,src,out,"--force-rpath") and calls(out) == b"35 99"
    return source, mutant

def pointer_case(w, tool):
    w.mkdir()
    data, roots = PAIR["prepare"](w)
    p = roots[0x6ffffff0]+8
    assert p == 65400 and PAIR["get"](data,p) == 130700
    for delta, accept in [(3,False),(8,True)]:
        b = bytearray(data)
        va = 0x10000+p+delta
        row = PAIR["get"](b,PAIR["get"](b,40)+17*64+24)+17*24
        struct.pack_into("<BBHQQ",b,row+4,1,0,0xfff1,va,1)
        src, out = w / f"hold-{delta}.so", w / "out.so"
        src.write_bytes(b)
        original = PAIR["calls"](src,va)
        assert all(v[:2] == (35,61) for v in original)
        assert (edit(tool,src,out) == 0) == accept
        if accept:
            assert all(v[:2] == (35,61) for v in PAIR["calls"](out,va))
            assert out.read_bytes()[p+delta] == b[p+delta]

def unversioned(w, baseline, tool):
    w.mkdir()
    for d in ["old","new"]: (w / d).mkdir()
    cc = ["cc","-nostdlib","-shared","-fPIC","-x","c","-"]
    provider = w / "old/libplain.so"
    subprocess.run([*cc,"-Wl,-soname,libplain.so","-o",provider],input="int api(void){return 35;}",text=True,check=True)
    shutil.copyfile(provider,w/"new/libplain.so")
    src = w/"client.so"
    subprocess.run([*cc,"-Wl,--disable-new-dtags,-rpath,$ORIGIN/old","-L"+str(w/"old"),"-lplain","-o",src],
                   input="extern int api(void); int answer(void){return api();} int second_need(void){return 99;}",text=True,check=True)
    assert b"VERSYM" not in subprocess.check_output(["readelf","-dW",src]) and calls(src) == b"35 99"
    a,b = w/"a.so",w/"b.so"
    assert not edit(baseline,src,a) and not edit(tool,src,b)
    assert a.read_bytes() == b.read_bytes() and calls(b) == b"35 99"

if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    baseline, tool = map(lambda f: Path(f).resolve(), sys.argv[1:3])
    with tempfile.TemporaryDirectory(prefix="elf-version-slots-") as temp:
        w = Path(temp)
        src, mutant = original_case(w,baseline,tool)
        pointer_case(w/"paired",tool)
        unversioned(w/"unversioned",baseline,tool)
        if len(sys.argv)>3:
            for other in [mutant,w/"byte-772.so",w/"byte-767.so"]:
                subprocess.run([*sys.argv[3:],"--run",HERE/"SlotTrace.lean",src,other],check=True)
    print("Public SET, subsequent dependency replacement, source ownership, and absent versions passed.")
