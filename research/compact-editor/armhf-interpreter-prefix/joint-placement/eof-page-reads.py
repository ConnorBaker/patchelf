"""Observe an EOF-based first RUNPATH in an isolated glibc guest on a tracked AMD64 or MIPS input."""
import argparse
import hashlib
from pathlib import Path
import resource
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE/"first-path-winners.py"))
symbols = runpy.run_path(str(HERE/"symbol-relocations.py"))
REQUEST = "/foo:/bar:/xxxxxxxxxxxxxxx"


def run(*args):
    return subprocess.run(args, capture_output=True, timeout=20)


def publish(tool, source, out, path):
    subprocess.run([tool,"--set-rpath",path,"--output",out,source],check=True)
    return out


def process_read(src, out, address):
    """At its linked entry point, have this AMD64 process write one byte from the requested VA."""
    data = bytearray(src.read_bytes())
    entry, = struct.unpack_from("<Q",data,24)
    pos = entry-0x400000
    code = bytes.fromhex("b801000000bf01000000be")+struct.pack("<I",address)+bytes.fromhex("ba010000000f0589c7b83c0000000f05")
    data[pos:pos+len(code)] = code  # exit(write(1, address, 1))
    out.write_bytes(data)
    out.chmod(0o755)
    return out


def amd64(a, root, d, output):
    # Put the source EOF inside an already mapped page while holding the bytes and LOAD origins fixed.
    data = bytearray(a.source.read_bytes())
    ph, = struct.unpack_from("<Q",data,32)
    stride, count = struct.unpack_from("<HH",data,54)
    row = next(ph+i*stride for i in range(count) if struct.unpack_from("<I",data,ph+i*stride)[0] == 1)
    same = d/"same-pages"
    struct.pack_into("<QQ",data,row+32,len(data),len(data))
    same.write_bytes(data)
    same.chmod(0o755)
    for src, address, old_read, new_read in [(a.source,0x401000,(242,b""),(1,b"/")),
                                             (same,0x400001+len(data),(1,b"\0"),(1,b"_"))]:
        # The extent change gives the same final RX extent in the specifically published EOF witness.
        final, accepted = output, False
        if a.candidate:
            new = d/"new"
            new.unlink(missing_ok=True)
            attempt = run(a.candidate,"--set-rpath",REQUEST,"--output",new,src)
            accepted = attempt.returncode == 0
            if accepted:
                final = new
            else:
                assert src == same and not new.exists(), attempt
                print("prepared source refused; checking the independent EOF placement")
        if accepted:
            original_reader = process_read(src,d/"original-reader",address)
            elected = publish(a.candidate,original_reader,d/"elected-reader",REQUEST)
            observed = run(a.qemu,"-L",root,elected)
            assert (observed.returncode,observed.stdout) == new_read
        for file,want in [(src,old_read),(final,new_read)]:
            probe = process_read(file,d/"read",address)
            log = d/"pages"
            ran = run(a.qemu,"-L",root,"-d","page","-D",log,probe)
            pages = log.read_text().rsplit("page layout changed",1)[-1]
            end = 0x401000 if file == a.source else 0x403000
            assert f"0000000000400000-{end:016x} {end-0x400000:016x} r-x" in pages
            assert "0000000000600000-0000000000601000 0000000000001000 rw-" in pages
            assert (ran.returncode,ran.stdout) == want, (file,address,ran)
        print(src.name,hex(address),old_read,new_read)
    debug = prior["debugger_slot"](a.source)
    for file in (a.source,output):
        word,rx,bss = prior["debug_at_entry"](a.qemu,root,file,[debug,0x4008e0,0x6008e0])
        assert word > 0x10000 and rx.to_bytes(8,"little") == b"GCC: (De" and bss == 0


def replay(a,d):
    root = d/"guest"
    data,width,endian,_,_,_,sections = symbols["table"](a.source)
    interp = sections[".interp"][1]
    loader = root/data[interp[4]+1:interp[4]+interp[5]-1].decode()
    loader.parent.mkdir(parents=True)
    loader.symlink_to(a.loader)
    default = root/"lib/libc.so.6"
    default.parent.mkdir(exist_ok=True)
    default.symlink_to(a.libc)
    provider = root/"foo/libc.so.6"
    provider.parent.mkdir()
    provider.symlink_to(a.libc)
    out = publish(a.candidate,a.source,d/"out",REQUEST) if a.candidate else a.published
    q = [a.qemu,"-L",root]
    old = run(*q,a.source)
    assert (old.returncode,old.stdout) == (0,b"Hello world\n")
    default.unlink()
    assert run(*q,a.source).returncode != 0
    nxt = publish(a.next,out,d/"again","/foo")
    for file,requested in [(out,REQUEST),(nxt,"/foo")]:
        b,_,_,_,_,_,ss = symbols["table"](file)
        _,at = symbols["static_symbol"](b,width,endian,ss,".dynstr")
        assert int.from_bytes(b[at:at+width],"little" if endian=="<" else "big") == ss[".dynstr"][1][3]
        assert run(a.next,"--print-rpath",file).stdout == requested.encode()+b"\n"
        assert b"libc.so.6 => /foo/libc.so.6" in run(*q,a.loader,"--list",file).stdout
        guest = run(*q,file)
        assert (guest.returncode,guest.stdout) == (0,b"Hello world\n")
    provider.unlink()
    assert all(run(*q,f).returncode != 0 for f in (out,nxt))
    default.symlink_to(a.libc)
    if width == 8:
        amd64(a,root,d,out)
    else:
        # The generic DT_DEBUG value stays zero; glibc writes the MIPS-specific indirection.
        dyn = sections[".dynamic"][1]
        entries = [(i,*struct.unpack_from(endian+"II",data,i)) for i in range(dyn[4],dyn[4]+dyn[5],8)]
        debug = next(i+dyn[3]-dyn[4]+4 for i,t,v in entries if t == 21)
        state = next(v for i,t,v in entries if t == 0x70000016)
        bss = sections[".bss"][1]
        for f in (a.source,out):
            inactive,rld,zero = prior["debug_at_entry"](a.qemu,root,f,[debug,state,bss[3]+bss[5]-4])
            assert inactive == 0 and rld > 0x10000 and zero == 0
    print(a.source.name,len(data),len(out.read_bytes()),hashlib.sha256(out.read_bytes()).hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("source","qemu","loader","libc","next"):
        cli.add_argument(arg,type=lambda x: Path(x).resolve())
    choice = cli.add_mutually_exclusive_group(required=True)
    for arg in ("candidate","published"):
        choice.add_argument("--"+arg,type=lambda x: Path(x).resolve())
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    with TemporaryDirectory(prefix="elf-first-path-") as work:
        replay(cli.parse_args(),Path(work))
