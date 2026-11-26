"""Require a new spelling and a new operand on the same linked DSO; run after lake build."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess
from needed_wire import MID, NEW, OLD, THEORY, edit, fixture, live, run, tags, watch_coordinate

DRIVER = ["lake", "env", "lean", "--run", "tests/Needed.lean"]


def check(work):
    sample = fixture(work,"A")
    root,source,_,before,old,_,later = sample
    desired = b"libfresh.so"
    assert desired not in before
    provider = root/desired.decode()
    run("cc","-shared","-fPIC","-nostdlib","-Wl,-soname,"+provider.name,"-x","c","-","-o",provider,
        input=b"int answer(void) { return 79; }")
    keep = watch_coordinate(source)
    pos = later+256
    width = len(desired)+1
    assert before[pos:pos+width]==bytes(width) and pos%256==old%256
    orig = source.read_bytes()
    pool_base = orig.index(before)
    outputs = []
    cases = [(pos-2,width+4,[keep],True), (pos-2,width+4,[],True),
             (pos-2,width+4,[pool_base+pos],True),
             (pos-2,width+4,[keep,pool_base+pos],False), (pos+1,width,[keep],False),
             (pos,0,[keep],False)]
    for start,length,held,allowed in cases:
        out = root/"edited.so"
        edit(DRIVER, source, out, desired.decode(), held, allowed, (start, length))
        if not allowed:
            continue
        after=out.read_bytes()
        observed_pool=after[pool_base:pool_base+len(before)]
        chosen = int.from_bytes(after[keep:keep+8],"little")
        assert start <= chosen <= start+length-len(desired)
        assert observed_pool == before[:chosen]+desired+b'\0'+before[chosen+width:]
        assert before[old:].split(b'\0',1)[0]==observed_pool[old:].split(b'\0',1)[0]==OLD
        if pool_base+pos in held:
            assert chosen>pos and after[pool_base+pos]==0
        if keep in held:
            assert chosen==pos and chosen!=start and live(out)==(79,old%256)
        assert tags(out)==([desired,MID,desired],tags(source)[1]) and live(out)==(79,chosen%256)
        outputs.append((start,length,held,chosen,live(out)))
    print("New spelling and moved DT_NEEDED reference, preserved original spelling and watched byte:",outputs)

    retained_path(sample, b"RUNPATH")
    legacy = work / "legacy"
    legacy.mkdir()
    retained_path(fixture(legacy, "A", legacy_rpath=True), b"RPATH")


def retained_path(sample, tag):
    root, source, _, pool, _, _, _ = sample
    path = b"$ORIGIN"
    wanted = b"libx.so"
    assert wanted not in pool and pool.count(path + b"\0") == 1
    (root / wanted.decode()).write_bytes((root / "libnew.so").read_bytes())
    start = pool.index(path + b"\0")
    alternate = start + 500
    width = len(path) + 1
    assert pool[alternate:alternate+width] == bytes(width)
    raw = source.read_bytes()
    base = raw.index(pool)
    duplicate = root / "duplicate-path.so"
    duplicate.write_bytes(raw[:base+alternate] + path + b"\0" + raw[base+alternate+width:])

    def read_paths(file):
        return re.findall(rb"\((RPATH|RUNPATH)\).*?\[(.*?)\]", run("readelf", "-dW", file).stdout)

    assert read_paths(source) == read_paths(duplicate) == [(tag, path)]
    assert live(source)[0] == live(duplicate)[0] == 31
    wide, moved = root / "wide.so", root / "moved-path.so"
    edit(DRIVER, source, wide, wanted.decode(), [], True, (start, 500 + width))
    edit(DRIVER, source, root / "refusal.so", wanted.decode(), [], False, (start, width))
    edit(DRIVER, duplicate, moved, wanted.decode(), [], True, (start, width))
    assert moved.read_bytes()[base+start:base+start+width] != path + b"\0"
    # A relative search directory can spell the same name as a NEEDED entry.
    case = root / "equal-names"
    providers = case / OLD.decode()
    providers.mkdir(parents=True)
    for lib in [OLD, MID, NEW]:
        (providers / lib.decode()).write_bytes((root / lib.decode()).read_bytes())
    equal = case / "requester.so"
    row = (15 if tag == b"RPATH" else 29).to_bytes(8, "little") + start.to_bytes(8, "little")
    assert raw.count(row) == 1
    operand = watch_coordinate(source)
    equal.write_bytes(raw.replace(row, row[:8] + raw[operand:operand+8]))
    assert read_paths(equal) == [(tag, OLD)] and live(equal, cwd=case)[0] == 31
    edit(DRIVER, equal, case / "edited.so", NEW.decode(), [], True)
    relocated = root.rename(root.with_name("relocated"))
    case = relocated / case.name
    assert tags(case / "edited.so")[0] == [NEW, MID, NEW]
    assert read_paths(case / "edited.so") == [(tag, OLD)] and live(case / "edited.so", cwd=case)[0] == 79
    for output in [relocated / wide.name, relocated / moved.name]:
        assert tags(output)[0] == [wanted, MID, wanted] and read_paths(output) == [(tag, path)]
        assert live(output)[0] == 79
    if tag == b"RUNPATH":
        source = relocated / source.name
        out = relocated / "repathed.so"
        run(*DRIVER, "--set-runpath", source, out, "$ORIGIN/private", str(start), "508", cwd=THEORY)
        assert tags(out)[0] == tags(source)[0] and read_paths(out) == [(tag, b"$ORIGIN/private")]
        private = relocated / "private"
        private.mkdir()
        for lib in [OLD, MID]:
            (relocated / lib.decode()).rename(private / lib.decode())
        try:
            live(source)
        except subprocess.CalledProcessError as err:
            assert OLD in err.stderr
        else:
            raise AssertionError("old search path still found the private providers")
        assert live(out)[0] == 31
    print(f"{tag.decode()}: [{start},{alternate + width}) retained the path; [{start},{start+width}) refused "
          "until the original offered another path spelling. Both edited packages called 79 after relocation.")


if __name__=="__main__":
    with TemporaryDirectory(prefix="elf-needed-pool-window-") as tmp:
        check(Path(tmp))
