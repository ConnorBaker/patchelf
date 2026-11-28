"""Exercise the actual GNU-linked interpreter, its section symbol, and original NOTE readers."""
import argparse
import os
from pathlib import Path
import struct
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[3]
SOURCE = Path(__file__).with_name("ExtendedInterpreterSource.lean")
WORD = struct.Struct("<Q")


def entries(data, header, shape):
    start, = WORD.unpack_from(data, header)
    count, = struct.unpack_from("<H", data, 56 if header == 32 else 60)
    parser = struct.Struct(shape)
    return [(start+i*parser.size, parser.unpack_from(data, start+i*parser.size)) for i in range(count)]


def sections(data):
    rows = entries(data, 40, "<IIQQQQIIQQ")
    name_index, = struct.unpack_from("<H", data, 62)
    names = rows[name_index][1][4]
    return {data[names+s[0]:].split(b"\0", 1)[0]: (i, pos, s) for i, (pos, s) in enumerate(rows)}


def reads(data):
    programs = entries(data, 32, "<II6Q")
    ip = next(p for _,p in programs if p[0] == 3)
    _,rx = next((pos,p) for pos,p in programs if p[0] == 1 and p[1] == 5)
    ss = sections(data)
    index,_,named = ss[b".interp"]
    _,_,symbols = ss[b".symtab"]
    syms = [(pos,struct.unpack_from("<IBBHQQ",data,pos)) for pos in range(symbols[4],symbols[4]+symbols[5],24)]
    cell, raw = next((pos,s) for pos,s in syms if s[1] % 16 == 3 and s[3] == index)
    obj = next(pos for pos,s in syms if s[1] == 4)
    mapped = rx[2]+ip[3]-rx[3]
    assert rx[3] <= ip[3] and ip[3]+ip[5] <= rx[3]+rx[5]
    return ip,rx,named,cell,raw[4],obj,(
        data[named[4]:named[4]+named[5]],data[ip[2]:ip[2]+ip[5]],data[mapped:mapped+ip[5]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    parser.add_argument("--retains-note", action="store_true", help="expect the complete original mapped carrier to survive")
    parser.add_argument("--lean",type=Path, help="Lean environment with the patched sources built")
    args = parser.parse_args()
    binary = args.binary.resolve()
    with tempfile.TemporaryDirectory(prefix="elf-interp-grant.") as d:
        tmp = Path(d)
        src, out = tmp/"simple",tmp/"out"
        sp.run(["/usr/bin/cc","-g","-O2","-Wl,-z,noexecstack",ROOT/"tests/simple.c","-o",src],check=True)
        original = src.read_bytes()
        assert original[:6] == b"\x7fELF\x02\x01", "requires an ELF64 little-endian GNU/Linux host"
        _,rx,_,sym,_,obj,wires = reads(original)
        tail,va = rx[2]+rx[5], rx[3]+rx[5]
        old = os.fsdecode(wires[0][:-1])
        long = str(tmp / ("i"*(169-len(str(tmp))-1)))
        os.symlink(old,long)
        held = bytearray(original)
        struct.pack_into("<BBHQQ",held,obj+4,1,0,0xfff1,va,1)
        comment = sections(original)[b".comment"][1]
        note = next(p for p,r in entries(original,32,"<II6Q") if r[0] == 4)
        foreign = struct.pack("<III4s4s",4,4,1,b"Foo\0",b"test")

        def check(name, data, accepted, pos=None, retained=None, note_scope=False):
            src.write_bytes(data)
            out.write_bytes(b"prior destination")
            out.chmod(src.stat().st_mode & 0o777)
            cmd = [binary,"--set-interpreter",name,"--output",out,src]
            result = sp.run(cmd,capture_output=True)
            assert (result.returncode == 0) == accepted, (cmd,result.stderr)
            if args.lean:
                rows = sp.check_output([args.lean,"--run",SOURCE,src,name],text=True).splitlines()
                assert any(line.split()[1] == "true" for line in rows) == accepted, rows
                if note_scope:
                    assert f"{tail} {'false' if args.retains_note else 'true'} false" in rows and f"{tail+len(foreign)} true true" in rows, rows
            if not accepted:
                assert out.read_bytes() == b"prior destination"
                return
            result = out.read_bytes()
            ip,after,_,_,value,_,wires = reads(result)
            assert ip[2] == pos and value == ip[3] == va+(pos-tail)
            assert all(wire == os.fsencode(name)+b"\0" for wire in wires)
            assert after[5] == after[6] == pos+len(name)+1-rx[2]
            assert sp.check_output([binary,"--print-interpreter",out]) == os.fsencode(name)+b"\n"
            sp.run([binary,"--set-interpreter",name,out], check=True)
            assert out.read_bytes() == result
            if retained is not None:
                assert result[retained] == data[retained]
            if name == long:
                assert sp.run([out],capture_output=True,check=True).stdout.strip() == b"Hello World"
            if note_scope:
                assert (result[tail:tail+len(foreign)] == foreign) == args.retains_note
                assert result[note:note+56] == data[note:note+56]

        for name in ("a"*30,long):
            check(name,original,True,tail)
            check(name,held,True,tail+1,tail)
        os.unlink(long)
        try:
            sp.run([out],check=True)
        except FileNotFoundError:
            pass
        else:
            raise AssertionError("kernel launched after withdrawing requested interpreter")
        for delta in (0,2):
            alias = bytearray(original)
            struct.pack_into("<QQ",alias,comment+24,sym+8+delta,1)
            check("a"*30,alias,delta == 2,tail,sym+8+delta)
        alias = bytearray(original)
        alias[tail:tail+len(foreign)] = foreign
        struct.pack_into("<QQQQ",alias,note+16,va,va,len(foreign),len(foreign))
        os.symlink(old,long)
        check(long,alias,True,tail+(len(foreign) if args.retains_note else 0),note_scope=True)
        # Use the same AT_PHDR and dlopen observer, electing the original NOTE.
        probe = Path(__file__).with_name("interpreter-size-byte.c").read_bytes()
        tag = b"p_type == 0x60000042"
        assert probe.count(tag) == 1
        observer = tmp/"note.so"
        sp.run(["cc","-fPIC","-shared","-x","c","-","-o",observer,"-ldl"],
               input=probe.replace(tag,b"p_type == PT_NOTE"),check=True)
        for file,loader,byte in [(src,old,4),(out,long,4 if args.retains_note else ord("/"))]:
            env = os.environ | {"LD_PRELOAD":str(observer),"TEST_INTERP":loader}
            output = sp.check_output([file],env=env,text=True)
            assert f"byte={byte} registered=1\nHello World" in output, output
        print("30- and 169-byte SET, repeat, actual exec/withdrawal, symbol low/neighbor and distinct mapped NOTE verified")


if __name__ == "__main__":
    main()
