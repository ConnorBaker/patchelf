"""Compare an O32 application's linked _DYNAMIC reading with the elected table."""
import argparse
import gzip
from pathlib import Path
import resource
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

from replay import HERE, run

rows = runpy.run_path(str(HERE/"debug-rows.py"))
dynamic, backing, directory, notes = (rows[k] for k in ("dynamic","backing","directory","notes"))
package = HERE.parents[1]/"production-cli-parity/foreign-official-mips-pages/version-filename-origin"


def check(a,w):
    def save(name,data):
        file = w/name
        file.write_bytes(data)
        file.chmod(0o755)
        return file

    def cross(name,*args):
        subprocess.run([a.binutils/("mipsel-linux-gnu-"+name),*args],check=True)

    source = bytearray(gzip.decompress((package/"source.gz").read_bytes()))
    pos,base,active,_ = dynamic(source)
    i, = [i for i,r in enumerate(active) if r[0]==21]
    source[pos+8*i:pos+8*len(active)] = source[pos+8*(i+1):pos+8*(len(active)+1)]
    original = save("source",source)
    donor,obj,elf,body = (w/f for f in ("donor","observer.o","linked","body"))
    # Export the archived executable's actual local symbol only in the linker input.
    cross("objcopy","--globalize-symbol","_DYNAMIC",original,donor)
    cross("as","-32","-mips32r2","-o",obj,HERE/"debug-compiled-root.S")
    rels = run("readelf","-Wr",obj)[0]
    assert all(any(kind in l and l.endswith(b"_DYNAMIC") for l in rels.splitlines())
               for kind in (b"R_MIPS_HI16",b"R_MIPS_LO16"))
    cross("ld","-EL","-m","elf32ltsmip","-R",donor,"--section-start=.observer=0x4005ac",
          "-e","observe","-o",elf,obj)
    cross("objcopy","-O","binary","-j",".observer",elf,body)
    code = body.read_bytes()
    assert base==0x40021c and len(code)<=0x40060c-0x4005ac
    at = backing(source,0x4005ac,4096)
    source[at:at+len(code)] = code
    plain = save("plain",source)
    # Enroll the same byte the instructions already read, through an absolute object.
    table, = [s for s in directory(source,False) if rows["word"](source,s+4)==2]
    sym = rows["word"](source,table+16)+45*16
    assert source[sym+12]==1 and rows["word"](source,sym+8)==1
    struct.pack_into("<I",source,sym+4,base+124)
    struct.pack_into("<H",source,sym+14,0xfff1)
    enrolled = save("enrolled",source)
    old = list(dynamic(source)[2])
    assert len(old)==27 and old[15][0]==0x70000035
    lib = w/"lib"
    lib.mkdir()
    for name in ("libfoo","libbar"):
        (lib/(name+".so")).write_bytes(gzip.decompress((package/(name+".gz")).read_bytes()))

    def guest(file,status):
        for mode in ([],["-E","LD_BIND_NOW=1"]):
            stdout,_ = run(a.qemu,"-L",a.sysroot,"-E","LD_LIBRARY_PATH="+str(lib),*mode,file,rc=status)
            if status!=127:
                assert stdout.splitlines()==[b"This is foo()!",b"This is bar()!"]
    def edit(tool,file,name,*flags,rc=0):
        out = w/name
        run(tool,*flags,"--output",out,file,rc=rc)
        assert out.exists() == (rc==0)
        return out
    def observe(file,tag,prior,byte,abi,outcome):
        data = file.read_bytes()
        _,_,active,_ = dynamic(data)
        assert [i for i,r in enumerate(active) if r[0]==21] == tag
        assert data[backing(data,base+124,4096)]==byte and data[backing(data,base-8,4096)]==abi
        oldpos = backing(data,base,4096)
        tags = list(struct.iter_unpack("<II",data[oldpos:oldpos+272]))
        stop = next(i for i,r in enumerate(tags) if r[0]==0)
        assert [i for i,r in enumerate(tags[:stop]) if r[0]==21] == prior
        guest(file,outcome)

    add = "--add-debug-tag"
    observe(enrolled,[],[],124,2,0)
    moved = edit(a.tail,enrolled,"moved",add)
    observe(moved,[0],[],124,2,0)
    fixed = edit(a.fixed,plain,"fixed",add)
    observe(fixed,[0],[0],16,2,65)
    edit(a.fixed,enrolled,"denied",add,rc=1)
    edit(a.tail,enrolled,"denied-keep","--no-clobber-old-sections",add,rc=1)
    cppkeep = edit(a.upstream,enrolled,"cpp-keep","--no-clobber-old-sections",add)
    observe(cppkeep,[0],[],0,0,64)
    data = bytearray(moved.read_bytes())
    assert data[pos:pos+272]==source[pos:pos+272]
    assert data[pos+8*len(old):pos+8*(len(old)+2)]==bytes(16)
    struct.pack_into("<II",data,pos+8*len(old),21,0)
    mirror = save("mirror",data)
    observe(mirror,[0],[27],124,2,28)
    data = bytearray(moved.read_bytes())
    assert old[0][0]==1
    struct.pack_into("<II",data,pos,21,0)
    first = save("first-old-row",data)
    observe(first,[0],[0],124,2,1)
    for file,prior,byte,outcome in [(moved,[],124,0),(mirror,[27],124,28),(first,[0],124,1),(fixed,[0],16,65)]:
        assert notes(file.read_bytes())==notes(source)
        for tool in (a.tail,a.upstream):
            renamed = edit(tool,file,file.name+"-"+("broader" if tool==a.tail else "cpp"),
                           "--replace-needed","libfoo.so","libmoo.so")
            guest(renamed,127)
            alias = lib/"libmoo.so"
            alias.symlink_to("libfoo.so")
            data = renamed.read_bytes()
            assert run(tool,"--print-needed",renamed)[0]==b"libmoo.so\nlibc.so.6\n"
            assert b"".join(notes(data))==b"".join(notes(source))
            if tool==a.tail:
                observe(renamed,[0],prior,byte,2,outcome)
            else:
                old_byte,old_abi = (0,0) if file==fixed else (19,167)
                observe(renamed,[0],[],old_byte,old_abi,64)
            alias.unlink()
    edit(a.fixed,fixed,"fixed-next","--replace-needed","libfoo.so","libmoo.so",rc=1)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("tail","fixed","upstream","qemu","sysroot","binutils"):
        parser.add_argument("--"+arg,type=lambda p:Path(p).resolve(),required=True)
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix="elf-linked-root-") as w:
        check(parser.parse_args(),Path(w))
    print("Linked application, requested/retained rows, private providers and following commands verified.")
