"""Compare a retained raw section, the symbol reached through it, and the next public edit."""
import argparse
from pathlib import Path
import struct
import runpy
from tempfile import TemporaryDirectory

from replay import run

HERE = Path(__file__).resolve().parent


def inspect(data, order):
    word, half = struct.Struct(order+"I"), struct.Struct(order+"H")
    at = lambda i: word.unpack_from(data,i)[0]
    sh = at(32)
    stride, count = half.unpack_from(data,46)[0], half.unpack_from(data,48)[0]
    rows = [sh+i*stride for i in range(count)]
    tab, = [r for r in rows if at(r+4) == 2]
    pos, size = at(tab+16), at(tab+20)
    cell, = [i for i in range(pos,pos+size,16) if half.unpack_from(data,i+14)[0] == 8 and data[i+12] == 3]
    return word, rows, tab, pos, size, cell


def check(work, arch, order, previous, candidate):
    source = bytearray((HERE.parents[2]/"tests/no-rpath-prebuild"/("no-rpath-"+arch)).read_bytes())
    word, rows, tab, old, size, _ = inspect(source,order)
    end = (len(source)+3)//4*4
    source.extend(bytes(end-len(source))+source[old:old+size])
    word.pack_into(source,tab+16,end)
    _, _, _, _, _, cell = inspect(source,order)
    old_va, = word.unpack_from(source,cell+4)
    assert old_va == 0x4003a8
    args = ["--set-rpath","$ORIGIN/aa","--output"]
    src, stale, corrected = (work/n for n in ("source","stale","corrected"))
    src.write_bytes(source)
    run(previous,*args,stale,src)
    run(candidate,*args,corrected,src,rc=1)
    raw = bytearray(stale.read_bytes())
    _, _, _, _, _, fresh = inspect(raw,order)
    new_va, = word.unpack_from(raw,rows[8]+12)
    assert new_va != old_va and word.unpack_from(raw,fresh+4)[0] == old_va
    assert run("readelf","-x",".symtab",src)[0] == run("readelf","-x",".symtab",stale)[0]
    assert f"{old_va:08x}     0 SECTION".encode() in run("readelf","-sW",stale)[0]
    # Only the type changes. The terminal symbol table now has no value to transport.
    untyped = source.copy()
    untyped[cell+12] = 0
    src.write_bytes(untyped)
    run(candidate,*args,corrected,src)
    assert run(candidate,"--print-rpath",corrected)[0] == b"$ORIGIN/aa\n"
    # Map this original physical word and enroll main's four-byte read with an
    # absolute OBJECT. No two declared sections acquire the same file bytes.
    addr = 0x400000+cell+4
    def observer(data, symtab):
        abs_row = symtab+74*16
        assert struct.unpack_from(order+"H",data,abs_row+14)[0] == 0xfff1
        struct.pack_into(order+"II",data,abs_row+4,addr,4)
        data[abs_row+12] = 0x11
        ops = (0x3c080040,0x8d020000+cell+4,0,0x03e00008,0x304200ff)
        struct.pack_into(order+"5I",data,0x510,*ops)
    rx = word.unpack_from(source,28)[0]+3*32
    struct.pack_into(order+"II",source,rx+16,cell+8,cell+8)
    observer(source,end)
    src.write_bytes(source)
    run(previous,*args,corrected,src,rc=1)
    run(candidate,*args,corrected,src,rc=1)
    # The old bytes and the *elected* copy now have different observers.
    raw[end:end+size] = source[end:end+size]
    new_tab = word.unpack_from(raw,tab+16)[0]
    observer(raw,new_tab)
    word.pack_into(raw,fresh+4,new_va)
    for data in [source,raw]:
        spans = sorted((pos,pos+n) for r in rows if word.unpack_from(data,r+4)[0] != 8
                       for pos,n in [struct.unpack_from(order+"II",data,r+16)] if n)
        assert all(a[1] <= b[0] for a,b in zip(spans,spans[1:]))
    corrected.write_bytes(raw)
    assert word.unpack_from(source,cell+4) == word.unpack_from(raw,cell+4) == (old_va,)
    assert run("readelf","-x",".symtab",src)[0] != run("readelf","-x",".symtab",corrected)[0]
    value = [x for x in run("readelf","-sW",corrected)[0].splitlines() if x.endswith(b" .dynstr")]
    assert len(value) == 1 and f"{new_va:08x}     0 SECTION".encode() in value[0]
    assert run(candidate,"--print-rpath",corrected)[0] == b"$ORIGIN/aa\n"
    print(arch,hex(old_va),hex(new_va),"old raw observer retained at",cell+4)
    return src, corrected


def kept_aarch64(work, args):
    pool = runpy.run_path(str(HERE.parents[1]/"denotation/tests/growth/pool-gap.py"))
    stock = pool["common"]["build"](work)
    raw = bytearray(stock.read_bytes())
    header, table = next((at,s) for at,s in pool["rows"](raw)[1] if s[1] == 2)
    assert len(raw) == 67728 and len(raw)%8 == 0
    struct.pack_into("<Q",raw,header+24,len(raw))
    raw.extend(raw[table[4]:table[4]+table[5]])
    src, wrong, stage = (work/n for n in ("terminal.so","wrong.so","stage.so"))
    src.write_bytes(raw)
    name = (b"$ORIGIN:"+b"a:"*4336)[:4336]
    run(args.previous,"--set-rpath",name,"--output",wrong,src)
    assert pool["common"]["roots"](wrong.read_bytes())[-2] == 932
    rows = run("readelf","-sW",wrong)[0].splitlines()
    assert any(b"0000000000000260" in line and line.endswith(b" .dynstr") for line in rows)
    run(args.candidate,"--set-rpath",name,"--output",work/"refused",src,rc=1)
    pool["place"](src,name,932,stage)
    out = pool["common"]["published"](args.candidate,stage,["--set-rpath",name],"typed.so")
    assert pool["watch"](out) == (31,46,79) and pool["common"]["live"](out,src,31)
    assert any(b"00000000000003a4" in line and line.endswith(b" .dynstr") for line in run("readelf","-sW",out)[0].splitlines())


def registered_row(work, args):
    watched = runpy.run_path(str(HERE/"section-observer.py"))["watched"]
    source = HERE.parents[2]/"tests/no-rpath-prebuild/no-rpath-mipsel"
    src = next(f for f, field, typed, _ in watched(source,work,"mipsel","<") if typed and field == "size")
    def observe(file, code):
        for mode in ([],["-E","LD_BIND_NOW=1"]):
            run(args.qemu,"-L",args.mipsel_root,"-E","LD_LIBRARY_PATH="+str(work),*mode,file,rc=code)
    observe(src,143)
    for tool in [args.previous.resolve(),args.candidate.resolve()]:
        first, following, alias = (work/name for name in ("first","following","libother.so.6"))
        run(tool,"--set-rpath","$ORIGIN/z","--output",first,src)
        observe(first,143)
        run(args.upstream,"--replace-needed","libc.so.6",alias.name,"--output",following,first)
        rows = run("readelf","-SW",following)[0]
        assert any(b"[40] .shstrtab" in line and b"00018f" in line for line in rows.splitlines())
        alias.symlink_to((args.mipsel_root/"lib/libc.so.6").resolve())
        observe(following,143)
        alias.unlink()
        observe(following,127)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("previous","candidate"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--upstream",type=Path,help="also run the registered row-40 guest with the supplied QEMU and sysroot")
    parser.add_argument("--aarch64",action="store_true",help="also rebuild the versioned AArch64 DSO on the native host")
    parser.add_argument("--qemu",type=Path)
    parser.add_argument("--mipsel-root",type=Path)
    opts = parser.parse_args()
    with TemporaryDirectory(prefix="elf-terminal-symbols-") as directory:
        for arch,order in (("mips",">"),("mipsel","<")):
            result = check(Path(directory),arch,order,opts.previous.resolve(),opts.candidate.resolve())
            if arch == "mipsel" and opts.qemu and opts.mipsel_root:
                for file in result:
                    file.chmod(0o755)
                    for mode in ([],["-E","LD_BIND_NOW=1"]):
                        run(opts.qemu,"-L",opts.mipsel_root,*mode,file,rc=0xa8)
        if opts.qemu and opts.mipsel_root and opts.upstream:
            registered_row(Path(directory),opts)
        if opts.aarch64:
            kept_aarch64(Path(directory),opts)
