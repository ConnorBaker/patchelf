"""Compare the named SONAME command with glibc's registered alias for a private file."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import takewhile
import re
import struct
import subprocess
import sys

from needed_version import upstream
from replacement_command import COMMAND
from table_extent import ENV, READERS, run, tags

FIRST, OLD, NEW = b"first.alias.so", b"old.alias.so", b"new.alias.so"


def package(root):
    private = root / "private.bin"
    symbols = "".join(f'int a{i}(void) __asm__("{n.decode()}"); int a{i}(void){{return 0;}}'
                      for i, n in enumerate((FIRST, OLD, NEW)))
    run("cc","-nostdlib","-shared","-fPIC","-Wl,--build-id=none,--spare-dynamic-tags=5,-rpath,new.alias.so:reserve",
        "-x","c","-","-o",private,input=("int alias_answer(void){return 73;}"+symbols).encode())
    clients = {}
    for name in (FIRST, OLD, NEW):
        link = root / name.decode()
        link.write_bytes(private.read_bytes())
        client = root / ("client-" + name.decode())
        run("cc","-nostdlib","-shared","-fPIC","-x","c","-","-L"+str(root),"-l:"+name.decode(),"-o",client,
            input=b"extern int alias_answer(void); int call(void){return alias_answer();}")
        assert tags(client)[0] == [name]
        link.unlink()
        clients[name] = client
    raw = bytearray(private.read_bytes())
    fields, *_, pool = READERS["roots"](raw, *READERS["rows"](raw))
    at = fields[-1][2] + 8
    assert raw[at:at+48] == bytes(48)
    inputs = [(private, [])]
    for label, names in [("single",[OLD]), ("empty",[b""]), ("duplicate",[FIRST,OLD])]:
        src = root / (label + ".bin")
        for i, name in enumerate(names):
            struct.pack_into("<QQ",raw,at+16*i,14,pool.index(name+b"\0") if name else 0)
        src.write_bytes(raw)
        inputs.append((src,names))
    natural = root / "ordinary.bin"
    run("cc","-nostdlib","-shared","-fPIC","-Wl,--build-id=none","-x","c","-","-o",natural,
        input=b"int alias_answer(void){return 73;}")
    assert NEW not in natural.read_bytes()
    return clients, inputs + [(natural, [])]


def sonames(file):
    return re.findall(rb"\(SONAME\).*?\[(.*?)\]",run("readelf","-dW",file).stdout)


def registered(provider, clients):
    call = "import ctypes,sys; p=ctypes.CDLL(sys.argv[1]); print(ctypes.CDLL(sys.argv[2]).call())"
    found = []
    for name, client in clients.items():
        probe = subprocess.run([sys.executable,"-c",call,provider,client],env=ENV,capture_output=True)
        if probe.returncode == 0:
            assert probe.stdout == b"73\n"
            found.append(name)
        else:
            assert name + b": cannot open shared object file" in probe.stderr, probe.stderr
    return found


def compare(tool, root, clients, inputs):
    output = root / "published.bin"
    for src, old in inputs:
        original = src.read_bytes()
        printed = old[-1] + b"\n" if old and old[-1] else b""
        assert sonames(src) == old and registered(src,clients) == list(filter(None,old[-1:]))
        assert run(tool,"--print-soname",src).stdout == printed
        flags = ["--set-soname",NEW]
        assert run(tool,*flags,"--output",output,src).stdout == b""
        quiet = output.read_bytes()
        for args in (["--print-soname",*flags],[*flags,"--print-soname"]):
            assert run(tool,*args,"--output",output,src).stdout == printed
            assert output.read_bytes() == quiet and src.read_bytes() == original
        assert sonames(output) == old[:-1]+[NEW]
        assert run(tool,"--print-soname",output).stdout == NEW + b"\n"
        assert registered(output,clients) == [NEW]


def sections(raw, ss):
    names = ss[struct.unpack_from("<H",raw,62)[0]][1][4]
    return {bytes(READERS["spelling"](raw,names+s[0])):(i,at,s) for i,(at,s) in enumerate(ss)}


def views(file):
    raw = file.read_bytes()
    ps, ss = READERS["rows"](raw)
    fields, *_, loaded = READERS["roots"](raw,ps,ss)
    named = sections(raw,ss)
    dynamic = named[b".dynamic"][2]
    def contents(s): return raw[s[4]:s[4]+s[5]]
    def read(pool, indices):
        return [pool[i:].split(b"\0",1)[0] if i < len(pool) else None for i in indices]
    entries = struct.iter_unpack("<QQ",contents(dynamic))
    indices = [v for k,v in takewhile(lambda row: row[0] != 0, entries) if k == 14]
    return (read(contents(named[b".dynstr"][2]),indices), read(contents(ss[dynamic[6]][1]),indices),
            read(loaded,[v for k,v,_ in fields if k == 14]))


def split_views(root, clients, duplicate, reference, candidate=None):
    raw = duplicate.read_bytes()
    *_, start, pool = READERS["roots"](raw,*READERS["rows"](raw))
    pool = pool.replace(NEW+b":reserve",NEW+b"\0reserve")
    copied = root/"two-choices.bin"
    copied.write_bytes(raw[:start]+pool+raw[start+len(pool):])
    first = pool.index(NEW+b"\0")
    common = pool.index(NEW+b"\0",first+1)
    shadow, control = root/"shadow", root/"control.bin"
    other = b"other.alias.so"
    image = bytearray(pool.replace(OLD+b"\0", NEW+b"\0").replace(FIRST+b"\0",other+b"\0"))
    image[first:first+len(NEW)] = b"bad.alias.so"
    shadow.write_bytes(image)
    run("objcopy","--add-section",f".aliasnames={shadow}",copied,control)
    raw = bytearray(control.read_bytes())
    _, ss = READERS["rows"](raw)
    byname = sections(raw,ss)
    si, sh, shadow_section = byname[b".aliasnames"]
    _, actual, real_section = byname[b".dynstr"]
    shname, realname = shadow_section[0], real_section[0]
    struct.pack_into("<I",raw,sh+4,3)
    for view in ["named","linked"]:
        data = bytearray(raw)
        if view == "named":
            struct.pack_into("<I",data,actual,shname)
            struct.pack_into("<I",data,sh,realname)
        else:
            struct.pack_into("<I",data,byname[b".dynamic"][1]+40,si)
        src, out = root/(view+".bin"), root/"split-out.bin"
        src.write_bytes(data)
        named = NEW if view == "named" else OLD
        assert run(reference,"--print-soname",src).stdout == named+b"\n"
        old = tuple([other,NEW] if role == view else [FIRST,OLD] for role in ("named","linked","loaded"))
        target = tuple(names[:-1]+[NEW] for names in old)
        assert views(src) == old
        assert registered(src,clients) == [OLD]
        # Both pools contain NEW at this other common index on both inputs.
        possible = bytearray(data)
        active = READERS["roots"](data,*READERS["rows"](data))[0]
        at = [operand for tag,_,operand in active if tag == 14][-1]
        struct.pack_into("<Q",possible,at,common)
        out.write_bytes(possible)
        assert views(out) == target and registered(out,clients) == [NEW]
        assert run(reference,"--print-soname",out).stdout == NEW+b"\n"
        args = ["--print-soname","--set-soname",NEW,"--output",out,src]
        assert run(reference,*args).stdout == named+b"\n"
        if view == "named":
            assert out.read_bytes() == data and registered(out,clients) == [OLD]
        else:
            assert views(out) == (target[0],[other,None],target[2]) and registered(out,clients) == [NEW]
        if candidate:
            out.write_bytes(b"previous output")
            p = subprocess.run([candidate,*args],env=ENV,capture_output=True)
            assert p.stdout == named+b"\n"
            assert p.returncode == 0 and views(out) == target and registered(out,clients) == [NEW]
            assert run(reference,"--print-soname",out).stdout == NEW+b"\n"


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-soname-") as tmp:
        work = Path(tmp)
        clients, inputs = package(work)
        reference = upstream(work)
        for binary in (reference, COMMAND):
            compare(binary,work,clients,inputs)
        split_views(work,clients,inputs[3][0],reference,COMMAND)
        print("Both commands edit the last active SONAME or insert it. glibc registered only the selected alias.")
