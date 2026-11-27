"""Compare the independent path construction with original bytes, actual loader and ordinary argv."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import tarfile
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE/"shared-package.py"))
extent = runpy.run_path(str(HERE/"independent-extents.py"))
choice = runpy.run_path(str(HERE/"path-choice.py"))
package, lib, other = shared["package"], shared["lib"], extent["loader"]["alternate"]
run = package["run"]
NAME = b"$ORIGIN/z"


def case(d, label):
    return shared["case_dir"](d,label)


def slot(raw):
    pool,index = choice["spelling_site"](raw,package)
    pos = pool+index
    old = raw[pos:].split(b"\0",1)[0]
    assert old == os.fsencode(lib.parent)
    return pos,len(old)


def fitted(raw,pos,width):
    result = bytearray(raw)
    result[pos:pos+width] = NAME+b"\0"+b"X"*(width-len(NAME)-1)
    assert result[pos+width] == 0 and len(result) == len(raw)
    return bytes(result)


def produce(src,out,policy,env,expected,extra=()):
    args = [src,out,policy,"accept" if expected is not None else "refuse",*map(str,extra)]
    result = subprocess.check_output(["lean","--run",HERE/"IndependentPathPackageCheck.lean",*args],env=env,text=True)
    if expected is None:
        assert not out.exists()
    else:
        assert out.read_bytes() == expected
    return result.strip()


def mapped(file,helper):
    rows = [p for _,p in package["rows"](file.read_bytes()) if p[0] == 4]
    args = [x for p in rows for x in [hex(p[3]),str(p[6])]]
    return [bytes.fromhex(l.split()[2].decode()) for l in run(helper,file,*args).splitlines() if l.startswith(b"fixed ")]


def relocation(root, published, link, libc, note_file, note_memory):
    prefix = root/"prefix"
    (prefix/"z").mkdir(parents=True)
    shutil.copy2(lib,prefix/"z/libz.so.1")
    shutil.copy2(published,prefix/"package.so")
    moved = root/"moved"
    prefix.rename(moved)
    file = moved/"package.so"
    assert shared["carriers"](file.read_bytes()) == note_file
    assert mapped(file,root/"observe") == note_memory
    assert package["named"](file,package["CACHE"]) is None
    assert package["named"](file,package["BUILD_ID"]) == note_file[1]
    assert run(root/"call",file,"declared") == b"42\n"
    want = moved/"z/libz.so.1"
    for argv in [[root/"call"],[link,"--library-path",libc,root/"call"]]:
        v,p,hits = extent["loader"]["call"](argv,file)
        assert (v,p,hits) == (b"1.3.2",want,[])
    (moved/"z").rename(moved/"withdrawn")
    for argv in [[root/"call"],[link,"--library-path",libc,root/"call"]]:
        result = subprocess.run([*argv,file],cwd="/",env={},capture_output=True)
        assert result.returncode or result.stdout.split()[1] != os.fsencode(want)


def native_pair(tool,src,root):
    answers = []
    for label,flags in [("bare",[]),("print",["--print-rpath"])]:
        out = root/(label+".so")
        p = subprocess.run([tool,*flags,"--set-rpath",os.fsdecode(NAME),"--output",out,src],capture_output=True)
        assert p.stdout == (os.fsencode(lib.parent)+b"\n" if flags else b"")
        answers.append((p.returncode,out.read_bytes() if out.exists() else None))
    assert answers[0] == answers[1]
    return answers[0]


def exercise(d,pinned,baseline,candidate,link,libc,env):
    package["compare"](d,pinned,pinned,lib)
    (_,_,joint),_ = shared["dedicated"]["sources"](d)
    copied = shared["copied_nominal"](joint)
    key,register = runpy.run_path(str(HERE/"residual-nix.py"))["registrar"](d/"nix-marker")
    for n in [124,104,120,123]:
        src,erased,_,tail = extent["witnesses"](copied,other,d,n)
        data = src.read_bytes()
        named,phslot,_,memory = shared["bindings"](data)
        pos,width = slot(data)
        ident = shared["carriers"](data)[1]
        assert shared["carriers"](data)[0] == shared["carriers"](erased.read_bytes())[0]
        assert extent["loader"]["call"]([link,"--library-path",libc,d/"call"],src)[:2] == (b"1.3.1",other)
        assert run(d/"call",src).split() == [b"1.3.2",os.fsencode(lib)]
        expected = fitted(erased.read_bytes(),pos,width)
        for mode in ["named","elected"]:
            folder = case(d,f"width-{n}-{mode}")
            if mode == "elected":
                e = bytearray(expected)
                e[memory:memory+named[5]] = bytes(named[5])
                expected = bytes(e)
            out = folder/"derived.so"
            comparison = produce(src,out,mode,env,expected,[phslot+32,pos+width])
            assert "commonWidth=false" in comparison
            produce(src,folder/"memory-veto.so",mode,env,None,[phslot+40])
            produce(src,folder/"path-veto.so",mode,env,None,[pos])
            relocation(folder,out,link,libc,shared["carriers"](data),[tail,ident])
            note = next(p for _,p in package["rows"](out.read_bytes()) if p[0] == 4)
            print(src.name,"file and VA",note[2:4],"widths",note[5:7],comparison,flush=True)
        bare_expected = fitted(erased.read_bytes(),pos,width)
        compare_public(src,d,pinned,baseline,candidate,bare_expected,link,libc)
        if n == 124:
            # Both elected descriptor copies name a private eligible hash here. The declared
            # record is foreign; changing its contents independently tests mandatory retention.
            alt_hash = other.parents[1].name[:32].encode()
            for foreign in [False,True]:
                folder = case(d,"marker-foreign" if foreign else "marker-cache")
                marked = bytearray(data)
                for off in [named[4],memory]:
                    start = marked.index(alt_hash,off,off+named[5])
                    marked[start:start+len(key)] = key
                if foreign:
                    _,_,ph,_ = shared["bindings"](data)
                    ordinary_hash = lib.parents[1].name[:32].encode()
                    start = marked.index(ordinary_hash,ph[2],ph[2]+ph[5])
                    marked[start:start+len(key)] = key
                inp = folder/"source.so";inp.write_bytes(marked)
                assert register(inp) and not register(inp,False)
                for mode in ["named","elected"]:
                    result = bytearray(bare_expected)
                    for i,(old,new) in enumerate(zip(data,marked)):
                        if old != new and result[i] == old: result[i] = new
                    if mode == "elected": result[memory:memory+named[5]] = bytes(named[5])
                    out = folder/(mode+".so")
                    produce(inp,out,mode,env,bytes(result))
                    assert register(out) == (foreign or mode == "named") and not register(out,False)
                    if mode == "named":
                        cli_dir = case(folder,"ordinary")
                        status,obtained = native_pair(candidate,inp,cli_dir)
                        assert status == 0 and obtained == out.read_bytes()
                        assert register(cli_dir/"bare.so") and not register(cli_dir/"bare.so",False)
                    print("eligible reference",mode,"in retained nominal",foreign,register(out),flush=True)
    for src,pos,size,advance in choice["originals"](joint,package,joint.read_bytes(),shared["bindings"],lib):
        data = src.read_bytes(); named,phslot,ph,mem = shared["bindings"](data)
        _,width = slot(data)
        sh,stride,rows = package["sections"](data)
        mid = bytearray(data)
        s = sh+stride*rows.index(named)
        mid[s:s+stride] = bytes(stride)
        mid[named[4]:named[4]+named[5]] = bytes(named[5])
        cut = size if advance else 0
        rest = data[mem+size:mem+ph[5]]
        struct.pack_into("<QQQQQ",mid,phslot+8,ph[2]+cut,ph[3]+cut,ph[4],len(rest),len(rest))
        mid[mem+cut:mem+cut+len(rest)] = rest
        # Preserve p_paddr exactly as the independent row requests it.
        expected = fitted(mid,pos,width)
        folder = case(d,src.stem+"-full")
        out = folder/"derived.so"
        comparison = produce(src,out,"named",env,expected)
        old = Path(str(out)+".common").read_bytes()
        changed = [i for i,(x,y) in enumerate(zip(old,expected)) if x != y]
        assert len(old) == len(expected) and changed == ([phslot+24] if advance else [])
        elected = folder/"all-frames.so"
        if advance:
            cleared = bytearray(expected)
            cleared[mem:mem+named[5]] = bytes(named[5])
            produce(src,elected,"elected",env,bytes(cleared))
        else:
            produce(src,elected,"elected",env,None)
        relocation(folder,out,link,libc,[rest,shared["carriers"](data)[1]],[rest,shared["carriers"](data)[1]])
        compare_public(src,d,pinned,baseline,candidate,expected,link,libc)
        print(src.name,comparison,flush=True)


def compare_public(src,d,pinned,baseline,candidate,expected,link,libc):
    for label,tool in [("cpp",pinned),("previous",baseline),("candidate",candidate)]:
        folder = case(d,src.stem+"-"+label)
        status,raw = native_pair(tool,src,folder)
        if label == "previous": assert status != 0 and raw is None
        if label == "candidate": assert status == 0 and raw == expected
        if label == "cpp": assert status == 0 and raw is not None
        if status == 0:
            bare = folder/"bare.so"
            assert run(tool,"--print-rpath",bare) == NAME+b"\n"
            assert package["named"](bare,package["CACHE"]) is None
            if src.stem.startswith("widths-"):
                original = src.read_bytes()
                pos,width = slot(original)
                assert sum(choice["spelling_site"](raw,package)) == pos
                if label == "cpp":
                    assert mapped(bare,d/"observe") == mapped(src,d/"observe")
                # The patched loader bypasses its cache for $ORIGIN. Restore only
                # this path field to distinguish an absent cache from a dormant one.
                restored = bytearray(raw)
                restored[pos:pos+width+1] = original[pos:pos+width+1]
                control = folder/"old-path.so"
                control.write_bytes(restored)
                via_cli = folder/"next-set.so"
                run(pinned,"--set-rpath",lib.parent,"--output",via_cli,bare)
                for again in [control,via_cli]:
                    version,target,hits = extent["loader"]["call"]([link,"--library-path",libc,d/"call"],again)
                    assert (version,target,hits) == ((b"1.3.1",other,[os.fsencode(other)]) if label == "cpp"
                                                    else (b"1.3.2",lib,[]))
            elif label == "cpp":
                assert len(mapped(bare,d/"observe")[0]) == len(mapped(src,d/"observe")[0])
        print(src.name,label,status,"matches full bytes",raw == expected,flush=True)


def official(d,pinned,baseline,candidate):
    checkout = d/"official"
    checkout.mkdir()
    revision = "2b4b49d36b62690860414dd127f567be4f1f3208"
    with subprocess.Popen(["git","-C",HERE.parents[1],"archive",revision],stdout=subprocess.PIPE) as archive:
        with tarfile.open(fileobj=archive.stdout,mode="r|") as files:
            files.extractall(checkout,filter="data")
        assert archive.wait() == 0
    for argv in [["./bootstrap.sh"],["./configure"],["make","-C","tests","-j4","libfoo.so","libbar.so","main"]]:
        subprocess.run(argv,cwd=checkout,check=True,stdout=subprocess.DEVNULL)
    entry = checkout/"src/patchelf"
    for label,tool in [("pinned",pinned),("previous",baseline),("candidate",candidate)]:
        entry.unlink(missing_ok=True)
        entry.symlink_to(tool)
        result = subprocess.run(["sh","-ex","build-resolution-cache-edits.sh"],cwd=checkout/"tests",
                                capture_output=True,text=True)
        print("official build-resolution-cache-edits.sh",label,result.returncode,
              result.stdout.strip().splitlines()[-1:] or result.stderr.strip().splitlines()[-2:],flush=True)
        if label == "pinned": assert result.returncode == 0


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ["pinned","baseline","candidate","loader","libc"]: cli.add_argument(arg,type=Path)
    cli.add_argument("--official",action="store_true",help="also run the untouched pinned upstream script")
    a=cli.parse_args()
    with TemporaryDirectory(prefix="elf-independent-path-package-") as work:
        d=Path(work)
        replay=runpy.run_path(str(HERE/"replay-build.py"))
        env=replay["environment"](d)
        replay["build"](d,env,[HERE/"IndependentPathPackageCheck.lean"])
        exercise(d,*[getattr(a,s).resolve() for s in ["pinned","baseline","candidate","loader","libc"]],env)
        if a.official: official(d,a.pinned.resolve(),a.baseline.resolve(),a.candidate.resolve())
