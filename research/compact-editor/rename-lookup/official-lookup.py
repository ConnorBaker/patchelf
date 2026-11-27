"""Compare the upstream rename fixture's symbol, relocation and loader readings."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT/"editor/tests"))
from comparison import UPSTREAM, sections, upstream


def wire(file):
    data = file.read_bytes()
    rows = sections(data)[2]
    dynsym = next(s for s in rows if s[1] == 11)
    pool = rows[dynsym[6]]
    names = []
    strings = []
    for p in range(dynsym[4],dynsym[4]+dynsym[5],dynsym[9]):
        i, = struct.unpack_from("<I",data,p)
        start = pool[4]+i
        names.append(data[start:data.index(0,start,pool[4]+pool[5])])
        strings.append(i)
    gnu = next(s for s in rows if s[1] == 0x6ffffff6)
    references = []
    for s in rows:
        if s[1] == 4:
            for p in range(s[4],s[4]+s[5],s[9]):
                info, = struct.unpack_from("<Q",data,p+8)
                references.append((info & 0xffffffff,info >> 32))
    return names,strings,pool[5],gnu,references


def guest(main, directory):
    env = dict(os.environ,LD_BIND_NOW="1",LD_LIBRARY_PATH=str(directory))
    return subprocess.run([main],env=env,capture_output=True)


def exercise(work, ref):
    tests, src = work/"tests",work/"src"
    tests.mkdir()
    src.mkdir()
    def original(path):
        return subprocess.check_output(["git","-C",ROOT,"show",f"{UPSTREAM}:tests/{path}"])
    recipes = original("Makefile.am").decode().split("\n\n")
    (tests/"sources.mk").write_text("\n\n".join(next(b for b in recipes if b.startswith(n+":"))
        for n in ["many-syms.c","many-syms-main.c"])+"\n")
    def run(*args):
        subprocess.run(args,cwd=tests,check=True,stdout=subprocess.DEVNULL)
    run("make","-f","sources.mk","many-syms.c","many-syms-main.c")
    run("cc","-fpic","-Wl,--disable-new-dtags","-shared","-L.","many-syms.c","-o","libmany-syms.so")
    run("cc","-pie","-fPIE","-Wl,--disable-new-dtags,-rpath-link=.","-L.","many-syms-main.c","-lmany-syms","-o","many-syms-main")
    script = tests/"rename-dynamic-symbols.sh"
    script.write_bytes(original(script.name))
    script.chmod(0o755)
    assert guest(tests/"many-syms-main",tests).returncode == 0
    paths = {"original": tests}
    for label,tool in [("broader",ROOT/"editor/.lake/build/bin/patchelf"),("upstream",ref)]:
        link = src/"patchelf"
        link.unlink(missing_ok=True)
        link.symlink_to(tool)
        run(script)
        paths[label] = (tests/"scratch"/script.stem/"env").rename(work/("output-"+label))
    norm = lambda name: name.removesuffix(b"_special_suffix")
    exports = {f"f{i}".encode() for i in range(1,2001)}
    minimum = sum(len(n+b"_special_suffix\0") for n in exports)
    print("Required spelling bytes for the 2,000 distinct exports:",minimum)
    old,_,_,old_hash,_ = wire(tests/"libmany-syms.so")
    ordinals = {name:i for i,name in enumerate(old)}
    for label,path in paths.items():
        for binary in ["libmany-syms.so","many-syms-main"]:
            file = path/binary
            names,indices,extent,h,rels = wire(file)
            wanted = b"f1" if label == "original" else b"f1_special_suffix"
            i = names.index(wanted)
            sub = [(kind,idx) for kind,idx in rels if names[idx] == wanted]
            if binary == "libmany-syms.so":
                moved = sum(i != ordinals[norm(n)] for i,n in enumerate(names) if norm(n) in exports)
                assert not any(norm(names[idx]) in exports for _,idx in rels)
                print(label,"provider moved ordinals",moved)
            else:
                assert len(sub) == 1
            buckets, = struct.unpack_from("<I",file.read_bytes(),h[4])
            print(label,binary,"f1 ordinal, st_name, .dynstr size, buckets, reloc",i,indices[i],extent,buckets,sub)
    good = paths["broader"]
    dso = good/"libmany-syms.so"
    names,_,_,h,_ = wire(dso)
    assert h[5] == old_hash[5]
    bad = work/"stale"
    bad.mkdir()
    late = bad/dso.name
    data = bytearray(dso.read_bytes())
    data[h[4]:h[4]+h[5]] = (tests/dso.name).read_bytes()[old_hash[4]:old_hash[4]+old_hash[5]]
    late.write_bytes(data)
    assert wire(late)[0] == names and b"f1_special_suffix" in subprocess.check_output(["nm","-D",late])
    assert guest(good/"many-syms-main",good).returncode == guest(good/"many-syms-main",paths["upstream"]).returncode == 0
    rejected = guest(good/"many-syms-main",bad)
    assert rejected.returncode == 127 and b"_special_suffix" in rejected.stderr
    print("Restoring only original GNU hash:",rejected.returncode,rejected.stderr.split(b":")[-1].decode().strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream",type=Path,help="already-built pinned upstream executable")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="patchelf-official-rename-") as tmp:
        work = Path(tmp)
        exercise(work,args.upstream.resolve() if args.upstream else upstream(work))
