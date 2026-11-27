"""Compare a transported nonallocated trailer and EOF on the official AMD64 first RUNPATH."""
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
eof = runpy.run_path(str(HERE / "eof-page-reads.py"))
symbols, prior = eof["symbols"], eof["prior"]


def place(src, out, cut):
    data, width, endian, sh, stride, _, ss = symbols["table"](src)
    assert (width, endian) == (8, "<")
    pool_index, old = ss[".dynstr"]
    pool = data[old[4]:old[4]+old[5]] + eof["REQUEST"].encode() + b"\0"
    size = len(pool)
    def moved(pos):
        return pos + size if pos >= cut else pos
    ph, = struct.unpack_from("<Q",data,32)
    pe, pn = struct.unpack_from("<HH",data,54)
    segments = [(at,struct.unpack_from("<II6Q",data,at)) for at in range(ph,ph+pe*pn,pe)]
    (rx_at,rx),(rw_at,rw) = [(at,p) for at,p in segments if p[0] == 1]
    assert rx[1] == 5 and rw[1] == 6 and rx[5] == rx[6]
    assert all(p[2]+p[5] <= cut for _,p in segments)
    assert all(s[1]==8 or not s[4] < cut < s[4]+s[5] for _,s in ss.values())
    assert all(s[1]==8 or s[4]<cut or (not s[2]&2 and moved(s[4])%max(s[8],1)==0) for _,s in ss.values())
    assert not sh < cut < sh+stride*len(ss) and moved(sh)%8==0
    b = bytearray(data[:cut] + pool + data[cut:])
    va = rx[3]+cut-rx[2]
    struct.pack_into("<QQ",b,rx_at+32,cut+size-rx[2],cut+size-rx[2])
    struct.pack_into("<Q",b,40,moved(sh))
    for index,s in ss.values():
        if s[1]!=8 and s[4]>=cut:
            struct.pack_into("<Q",b,moved(sh)+index*stride+24,moved(s[4]))
    struct.pack_into("<QQQ",b,moved(sh)+pool_index*stride+16,va,cut,size)
    _, symbol = symbols["static_symbol"](data,width,endian,ss,".dynstr")
    struct.pack_into("<Q",b,moved(symbol),va)
    _, dyn = ss[".dynamic"]
    for at in range(dyn[4],dyn[4]+dyn[5],16):
        tag, value = struct.unpack_from("<QQ",b,at)
        if tag in (5,10):
            struct.pack_into("<Q",b,at+8,va if tag==5 else size)
        if tag == 0:
            assert value == 0 and b[at+16:at+32] == bytes(16)
            struct.pack_into("<QQ",b,at,29,old[5])
            break
    else:
        raise ValueError("missing terminator")
    out.write_bytes(b)
    out.chmod(0o755)
    # All sections keep their ordinals, alignments, and unrelated payloads.
    _,_,_,newsh,_,_,ns = symbols["table"](out)
    assert newsh == moved(sh) and ns.keys() == ss.keys() and ns[".bss"] == ss[".bss"]
    assert b[rw_at:rw_at+pe] == data[rw_at:rw_at+pe]
    for name,(i,s) in ss.items():
        j,t = ns[name]
        assert i==j
        if name == ".dynstr":
            assert (t[3],t[4],t[5]) == (va,cut,size) and b[cut:cut+size] == pool
        elif s[1]!=8:
            assert t == (*s[:4],moved(s[4]),*s[5:])
            old_bytes = bytearray(data[s[4]:s[4]+s[5]])
            if name == ".symtab":
                struct.pack_into("<Q",old_bytes,symbol-s[4],va)
            if name != ".dynamic":
                assert b[t[4]:t[4]+t[5]] == old_bytes
    return va, sum(s[1]!=8 and s[4]>=cut for _,s in ss.values())


def check(src, qemu, loader, libc, editor, work):
    root = work/"root"
    for name,target in [("lib64/ld-linux-x86-64.so.2",loader),("lib/libc.so.6",libc),("foo/libc.so.6",libc)]:
        p=root/name; p.parent.mkdir(parents=True,exist_ok=True); p.symlink_to(target)
    guest=[qemu,"-L",root]
    run=eof["run"]
    assert run(*guest,src).stdout == b"Hello world\n"
    data,_,_,_,_,_,ss=symbols["table"](src)
    comment=ss[".comment"][1]
    header_va=0x400000
    debug=prior["debugger_slot"](src)
    files=[src]
    for index,cut in enumerate([len(data),comment[4],comment[4]+comment[5]]):
        out=work/f"out-{index}"
        va,shifted=place(src,out,cut)
        files.append(out)
        print(f"pool {va:#x} at {cut:#x}; {shifted} transported sections; size {out.stat().st_size}")
        assert run(editor,"--print-rpath",out).stdout == eof["REQUEST"].encode()+b"\n"
        for options in [["--debug-dump=info","--debug-dump=rawline"],["--dyn-syms","-W"],["-V","-W"]]:
            assert subprocess.check_output(["readelf",*options,out]) == subprocess.check_output(["readelf",*options,src])
    # The process itself issues each byte read at the same original address.
    page=prior["debug_at_entry"](qemu,root,src,range(header_va,header_va+4096,8))
    live=b"".join(word.to_bytes(8,"little") for word in page)
    assert live==data[:4096] and eof["REQUEST"].encode()+b"\0" not in live
    probes=[header_va+4096,header_va+comment[4],header_va+ss[".debug_aranges"][1][4]]
    wanted=[[(242,b""),(1,b"G"),(1,b",")],[(1,b"/"),(1,b"G"),(1,b",")],
            [(242,b""),(1,b"\0"),(1,b".")],[(242,b""),(1,b"G"),(1,b"\0")]]
    for file,expect in zip(files,wanted):
        for va,target in zip(probes,expect):
            proc=run(*guest,eof["process_read"](file,work/"reader",va))
            assert (proc.returncode,proc.stdout)==target,(file,va,proc)
        debug_word,bss,comment_word,dwarf_word=prior["debug_at_entry"](
            qemu,root,file,[debug,ss[".bss"][1][3],*probes[1:]])
        assert debug_word>0x10000 and bss==0
        assert [comment_word%256,dwarf_word%256]==[v[1][0] for v in expect[1:]]
    (root/"lib/libc.so.6").unlink()
    assert run(*guest,src).returncode!=0
    for index,file in enumerate(files[1:]):
        nxt=eof["publish"](editor,file,work/f"again-{index}","/foo")
        for f in [file,nxt]:
            assert run(*guest,f).stdout==b"Hello world\n"
            assert b"libc.so.6 => /foo/libc.so.6" in run(*guest,loader,"--list",f).stdout
    (root/"foo/libc.so.6").unlink()
    assert all(run(*guest,f).returncode!=0 for f in [*files[1:],*(work/f"again-{i}" for i in range(3))])


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-in-page-") as tmp:
        check(*(Path(x).resolve() for x in sys.argv[1:]),Path(tmp))
