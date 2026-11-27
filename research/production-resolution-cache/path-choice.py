"""Change exactly how far the surviving foreign note observes into the old RUNPATH."""
import os
from pathlib import Path
import runpy
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def originals(shared, package, data, bindings, lib):
    named, phslot, note, mapped = bindings(data)
    sh, stride, sections = package["sections"](data)
    dynamic, = [s for s in sections if s[1] == 6]
    strings = sections[dynamic[6]]
    pool = data[strings[4]:strings[4]+strings[5]]
    index = pool.index(os.fsencode(lib.parent)+b"\0")
    load, = [at for at,p in package["rows"](data) if p[0] == 1 and p[3] == note[3]]
    strtab, = [at for at in range(dynamic[4],dynamic[4]+dynamic[5],16) if struct.unpack_from("<Q",data,at)[0] == 5]
    frame = mapped+named[5]
    address, dest = note[3]+named[5]+16, frame+16
    for count in [index,index+1]:
        out = bytearray(data)
        width = 16 + (count+3)//4*4
        assert width <= named[5] and dest+len(pool) <= len(data)
        out[frame:dest] = struct.pack("<III",4,count,17)+b"PKG\0"
        out[dest:dest+len(pool)] = pool
        struct.pack_into("<QQ",out,load+32,named[5]+16+len(pool),named[5]+16+len(pool))
        struct.pack_into("<QQ",out,phslot+32,named[5]+width,named[5]+width)
        struct.pack_into("<QQ",out,sh+stride*sections.index(strings)+16,address,dest)
        struct.pack_into("<Q",out,strtab+8,address)
        src = shared.with_name(f"path-choice-{count}.so")
        src.write_bytes(out)
        yield src,dest+index,named[5],count == index


def spelling_site(data,package):
    sections = package["sections"](data)[2]
    dynamic, = [s for s in sections if s[1] == 6]
    index, = [value for at in range(dynamic[4],dynamic[4]+dynamic[5],16)
              for tag,value in [struct.unpack_from("<QQ",data,at)] if tag == 29]
    return sections[dynamic[6]][4],index


def exercise(d,shared,tool,env,helpers):
    package,lib = helpers["package"],helpers["lib"]
    run,live,nominal = helpers["run"],helpers["live"],helpers["carriers"]
    key,register = runpy.run_path(str(HERE/"residual-nix.py"))["registrar"](d/"nix-path-choice")
    source,sites = helpers["marked"](shared,key,False)
    for src,pos,cut,advances in originals(shared,package,source,helpers["bindings"],lib):
        case = helpers["case_dir"](d,src.stem)
        original = src.read_bytes()
        old_site = spelling_site(original,package)
        ident = bytes.fromhex(run("readelf","-n",src).split(b"Build ID: ")[1].split()[0].decode())
        before = nominal(original)
        assert before == live(src,d/"observe")
        want = [before[0][cut:],before[1]]
        assert len(sites) == 2 and original.count(key) == 2 and register(src)
        version,provider = run(d/"call",src).split()
        assert provider == os.fsencode(lib) and run(tool,"--print-rpath",src).strip() == os.fsencode(lib.parent)
        subprocess.run(["lean","--run",HERE/"JointPathCheck.lean",src,case,"advance" if advances else "stay"],
                       env=env,check=True)
        subprocess.run(["lean","--run",HERE/"SharedPathSuccessCheck.lean",src,"named","accept"],env=env,check=True)
        for tag in ["advance","stay"]:
            mid = case/(tag+"-erased.so")
            assert live(mid,d/"observe") == nominal(mid.read_bytes()) == want
            assert run(d/"call",mid).split() == [version,provider] and mid.read_bytes()[pos] == ord("/")
            final = case/(tag+".so")
            # The broader public setter can also use a different string placement.
            ordinary = case/(tag+"-ordinary.so")
            run(tool,"--set-rpath","$ORIGIN/z","--output",ordinary,mid)
            assert live(ordinary,d/"observe") == nominal(ordinary.read_bytes()) == want
            assert run(tool,"--print-rpath",ordinary) == b"$ORIGIN/z\n"
            if not final.exists():
                result = ordinary.read_bytes()
                assert tag == "advance" and not advances and result[pos] == ord("/") and len(result) == len(original)
                new_site = spelling_site(result,package)
                assert new_site[0] != old_site[0] and new_site[1] != old_site[1]
                moved = helpers["case_dir"](case,"alternate-string-pool")
                helpers["dedicated"]["PATH_REPLAY"]["relocate"](moved,ordinary,tool,lib,version,ident)
                print("public SET changed pool and index",old_site,new_site,flush=True)
                continue
            out = final.read_bytes()
            assert spelling_site(out,package) == old_site and len(out) == len(original)
            assert out[pos] == ord("$") and live(final,d/"observe") == nominal(out) == want
            assert out.count(key) == int(tag == "advance")
            assert register(final) == (tag == "advance") and not register(final,admit=False)
            moved = helpers["case_dir"](case,tag)
            helpers["dedicated"]["PATH_REPLAY"]["relocate"](moved,final,tool,lib,version,ident)
        assert (case/"selected.so").read_bytes() == (case/("advance.so" if advances else "stay.so")).read_bytes()
        if advances:
            assert (case/"advance.so").read_bytes() != (case/"stay.so").read_bytes()
        print(src.name,"old path at",pos,"foreign bytes",len(want[0]),"advance/stay fits",advances,True,
              "selected registration",register(case/"selected.so"),flush=True)
