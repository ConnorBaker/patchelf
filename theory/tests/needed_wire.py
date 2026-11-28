"""Independent whole-ELF boundary check; run with the pinned Lake on PATH."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

THEORY = Path(__file__).resolve().parents[1]
OLD, MID, NEW = b"libold.so", b"libmid.so", b"libnew.so"
ORDER = [OLD, MID, OLD]
ENV = {"PATH":os.environ["PATH"], "LC_ALL":"C"}


def run(*args, **kw):
    return subprocess.run(args, env=ENV, check=True, capture_output=True, **kw)


def tags(file):
    text = run("readelf","-dW",file).stdout
    return (re.findall(rb"\(NEEDED\).*?\[(.*?)\]", text),
            int(re.search(rb"\(STRTAB\)\s+(0x[0-9a-f]+)",text)[1],16))


def live(file, cwd=None):
    script = "import ctypes,sys; f=ctypes.CDLL(sys.argv[1]); print(f.call(),f.watched())"
    return tuple(map(int,run(sys.executable,"-c",script,file,cwd=cwd).stdout.split()))


def watch_coordinate(file):
    # This file byte comes from the independently linked application symbol.
    listing = run("nm","-n",file).stdout
    va = int(re.search(rb"^([0-9a-f]+)\s+\w\s+watched_index$",listing,re.M)[1],16)
    for row in run("readelf","-lW",file).stdout.splitlines():
        words = row.split()
        if words[:1] == [b"LOAD"]:
            offset,start,size = (int(words[i],16) for i in (1,2,4))
            if start <= va < start+size:
                return offset+va-start
    raise AssertionError("unmapped application symbol")


def fixture(work, variant, legacy_rpath=False, *, build_id="none"):
    root = work/variant
    root.mkdir()
    for name,symbol,answer in (("old","answer",31),("new","answer",79),("mid","middle",0),("dup","unused",0)):
        lib = f"lib{name}.so"
        run("cc","-shared","-fPIC","-nostdlib","-Wl,-soname,"+lib,"-x","c","-","-o",root/lib,
            input=f"int {symbol}(void) {{ return {answer}; }}".encode())
    src = root/"requester.so"
    reserve = b"Q"*820
    code = b"""extern int answer(void),middle(void); extern volatile unsigned char watched_index;
int call(void) { return answer()+middle(); } int watched(void) { return watched_index; }
"""
    extra = [] if variant=="A" else ["-Wl,--hash-style=both"]
    if legacy_rpath:
        extra.append("-Wl,--disable-new-dtags")
    if variant=="B":
        code += b"int extra_export_that_changes_the_pool_and_its_location(void) { return 12; }"
    run("cc","-shared","-fPIC","-nostdlib",f"-Wl,--build-id={build_id},--no-as-needed",
        "-Wl,--defsym,watched_index=_DYNAMIC+8","-Wl,-rpath,$ORIGIN:"+reserve.decode(),
        *extra,"-x","c","-","-L"+str(root),"-lold","-lmid","-ldup","-o",src,input=code)
    assert tags(src)[0] == [OLD,MID,b"libdup.so"]
    pool_file = root/"pool"
    run("objcopy","--dump-section",f".dynstr={pool_file}",src,root/"discard.so")
    pool = pool_file.read_bytes()
    data = src.read_bytes()
    assert data.count(pool)==1 and pool.count(b"libdup.so\0")==1
    original = pool.index(OLD+b"\0")
    begin = pool.index(b"$ORIGIN:"+reserve)+7
    first = begin + (12 if variant=="A" else 45)
    if first%256 == original%256: first += 1
    later = first+len(NEW)+1
    later += (original-later)%256
    assert later+len(NEW)+1 <= begin+len(reserve)
    # Create ONLY the inputs. No code here writes a dynamic-table operand.
    def prepare(file, duplicate):
        raw = bytearray(pool.replace(b"libdup.so\0",OLD+b"\0"))
        raw[begin:begin+1+len(reserve)] = bytes(1+len(reserve))
        for i in ([first,later] if duplicate else [first]):
            raw[i:i+len(NEW)] = NEW
        file.write_bytes(data.replace(pool,bytes(raw)))
        assert tags(file)[0] == ORDER and live(file)==(31,original%256)
        return bytes(raw)
    duplicate = root/"two.so"
    two = prepare(duplicate,True)
    unique = root/"one.so"
    prepare(unique,False)
    return root, duplicate, unique, two, original, first, later


def edit(exe_args, src, dest, name, keep, accepted, window=(0,0)):
    orig = src.read_bytes()
    dest.write_bytes(b"previous publication")
    p = subprocess.run([*exe_args,src,dest,OLD.decode(),name,*map(str,window),*map(str,keep)],
                       cwd=THEORY,env=ENV,capture_output=True)
    assert p.returncode == int(not accepted) and not p.stdout and not p.stderr, (p.returncode,p.stdout,p.stderr)
    assert src.read_bytes()==orig
    if not accepted:
        assert dest.read_bytes()==b"previous publication"


def check(work, exe_args):
    samples = [fixture(work,v) for v in ("A","B")]
    published = []
    for root,two,one,pool,old,first,later in samples:
        coord = watch_coordinate(two)
        result = root/"out.so"
        for source,keep,allowed in [(two,[],True),(two,[coord],True),(one,[],True),(one,[coord],False)]:
            edit(exe_args,source,result,NEW.decode(),keep,allowed)
            if not allowed: continue
            names,new_root = tags(result)
            assert new_root==tags(source)[1] and names==[NEW,MID,NEW]
            elected = int.from_bytes(result.read_bytes()[coord:coord+8],"little")
            assert elected in ([later] if keep else ([first,later] if source==two else [first]))
            assert live(result)==(79,elected%256)
            if source==two and not keep:
                unconstrained = elected
                assert unconstrained==first and unconstrained%256!=old%256
            if keep:
                assert elected%256==old%256
                paired = root/"paired.so"
                result.rename(paired)
                published.append((paired,pool,elected))
        edit(exe_args,two,result,"libabsent.so",[],False)
        print(f"{root.name}: DT_STRTAB {tags(two)[1]}, old index {old}, unconstrained {unconstrained}, "
              f"retained-byte choice {later}; 3 ordered entries, provider 31 -> 79")
    assert tags(samples[0][1])[1] != tags(samples[1][1])[1]
    assert samples[0][4]!=samples[1][4] and published[0][2]!=published[1][2]
    for (file,pool,index),(_,donor,_) in (published, list(reversed(published))):
        # Negative controls exchange complete pool contents at each file's own root.
        # Every dynamic word in these controls comes from an actual Lean output.
        swapped=donor[:len(pool)].ljust(len(pool),b'\0')
        data=file.read_bytes()
        assert data.count(pool)==1
        crossed=file.with_name("crossed.so")
        crossed.write_bytes(data.replace(pool,swapped))
        first_name=tags(crossed)[0][0]
        assert first_name==swapped[index:].split(b'\0',1)[0] and first_name!=NEW
    print("Both crossed outputs disagree with the requested name; absent name and unique conflicting witness refuse.")


if __name__=="__main__":
    with TemporaryDirectory(prefix="elf-needed-wire-") as tmp:
        check(Path(tmp),["lake","env","lean","--run","tests/Needed.lean"])
