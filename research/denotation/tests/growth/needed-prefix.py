"""Compare prefix-preserving pool growth on two linked ELF64LE test packages.

Only the fixture's ordinary, sectioned, unversioned requester is in this experiment.
The caller supplies the old and new dependency names. The retained index readings
include the old NEEDED spelling; the raw NEEDED indices can change.
With the pinned SDK on PATH and theory built, pass --mathlib PATH to compile
the archived growth proof and replay NeededFromGrowth.lean on the same originals.
"""
import argparse
import os
from pathlib import Path
from struct import pack_into, unpack_from
import subprocess
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "theory/tests"))
from needed_wire import MID, OLD, THEORY, fixture, live, tags
from replacement_command import COMMAND, alias_case, call_alias, upstream


def rows(raw):
    assert raw[:6] == b"\x7fELF\x02\x01"
    phoff, shoff = unpack_from("<QQ", raw, 32)
    phent, phnum, shent, shnum = unpack_from("<HHHH", raw, 54)
    assert (phent, shent) == (56, 64)
    ps = [(i, unpack_from("<IIQQQQQQ", raw, i)) for i in range(phoff, phoff+phent*phnum, phent)]
    ss = [(i, unpack_from("<IIQQQQIIQQ", raw, i)) for i in range(shoff, shoff+shent*shnum, shent)]
    return ps, ss


def spelling(pool, i):
    return pool[i:pool.index(0, i)]


def roots(raw, ps, ss):
    dynamic, = [p for _,p in ps if p[0] == 2]
    fields = []
    for i in range(dynamic[2], dynamic[2]+dynamic[5], 16):
        tag, value = unpack_from("<QQ", raw, i)
        if tag == 0:
            break
        fields.append((tag, value, i+8))
    address, = [(val, i) for tag,val,i in fields if tag == 5]
    size, = [(val, i) for tag,val,i in fields if tag == 10]
    owner, = [p for _,p in ps if p[0] == 1 and p[3] <= address[0] and address[0]+size[0] <= p[3]+p[5]]
    start = owner[2]+address[0]-owner[3]
    pool = bytes(raw[start:start+size[0]])
    section, = [i for i,s in ss if s[1] == 3 and (s[3], s[4], s[5]) == (address[0], start, size[0])]
    return fields, address[1], size[1], section, start, pool


def extend(src, old, new, *, bypass_bss=False):
    raw = bytearray(src.read_bytes())
    ps, ss = rows(raw)
    loads = [(i,p) for i,p in ps if p[0] == 1]
    terminal, last = loads[-1]
    assert last[1] == 6 and all(p[3]+p[6] <= last[3]+last[6] for _,p in loads)
    if last[5] != last[6] and not bypass_bss:
        return None
    fields, address, size, section, start, pool = roots(raw,ps,ss)
    assert pool[-1] == 0 and new+b"\0" not in pool
    appended = pool+new+b"\0"
    # Start after the original file's last partial page for every supported page size.
    pos = (len(raw)+65535)//65536*65536
    va = last[3]+pos-last[2]
    raw.extend(bytes(pos-len(raw))+appended)
    for tag, index, at in fields:
        if tag == 1 and spelling(pool, index) == old:
            pack_into("<Q", raw, at, len(pool))
    pack_into("<Q", raw, address, va)
    pack_into("<Q", raw, size, len(appended))
    pack_into("<QQ", raw, terminal+32, len(raw)-last[2], len(raw)-last[2])
    pack_into("<QQQ", raw, section+16, va, pos, len(appended))
    assert raw[start:start+len(pool)] == pool
    out = src.with_name("grown-"+src.name)
    out.write_bytes(raw)
    fresh = out.read_bytes()
    *_, actual = roots(fresh, *rows(fresh))
    assert actual == appended and all(spelling(actual,i) == spelling(pool,i) for i in range(len(pool)))
    return out


def bss_subscriber(src):
    raw = bytearray(src.read_bytes())
    ps, ss = rows(raw)
    header, last = [(i,p) for i,p in ps if p[0] == 1][-1]
    assert last[5] == last[6]
    pack_into("<Q", raw, header+40, last[5]+1)
    prior = set()
    for _,sym in ss:
        if sym[1] in (2, 11):
            names = ss[sym[6]][1]
            for i in range(sym[4], sym[4]+sym[5], sym[9]):
                index, = unpack_from("<I", raw, i)
                if spelling(raw, names[4]+index) == b"watched_index":
                    prior.add(unpack_from("<Q", raw, i+8)[0])
                    pack_into("<Q", raw, i+8, last[3]+last[5])
    # GNU ld resolved the local symbol into a RELATIVE relocation for the GOT.
    origin, = prior
    addend, = [i+16 for _,s in ss if s[1] == 4 for i in range(s[4], s[4]+s[5], s[9])
               if unpack_from("<Q",raw,i+16)[0] == origin and unpack_from("<Q",raw,i+8)[0] >> 32 == 0]
    pack_into("<Q", raw, addend, last[3]+last[5])
    bss = src.with_name("bss.so")
    bss.write_bytes(raw)
    return bss, raw[last[2]+last[5]]


def symbol_strings(raw):
    _, sections = rows(raw)
    symbols, = [s for _,s in sections if s[1] == 11]
    offset, s = sections[symbols[6]]
    assert s[1] == 3
    return offset, raw[s[4]:s[4]+s[5]]


def archive_environment(work, mathlib):
    denotation = Path(__file__).resolve().parents[2]
    directories = [denotation, denotation.parent/"new-design-probes", denotation/"comparison/growth"]
    sources = {p.stem:p for d in directories for p in d.glob("*.lean")}
    imports = work/"imports"
    imports.mkdir()
    search = [str(imports)]
    for project in [THEORY, mathlib]:
        query = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=project,text=True)
        search.extend(str((project/path).resolve()) for path in query.strip().split(os.pathsep))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search))

    def compile_module(name):
        source = sources[name]
        target = imports/(name+".olean")
        if target.exists():
            return
        for line in source.read_text().splitlines():
            if line.startswith("import "):
                for dependency in line.split()[1:]:
                    if dependency in sources:
                        compile_module(dependency)
        subprocess.run(["lean","-R",source.parent,"-o",target,source],env=env,check=True)

    compile_module("GrowthAllocationClosure")
    return env


def check(work, mathlib):
    env = archive_environment(work, mathlib) if mathlib else None
    driver = Path(__file__).with_name("NeededFromGrowth.lean").resolve()
    for variant in ("A", "B"):
        root, src, _, pool, old, _, _ = fixture(work,variant)
        (root/"box").write_bytes((root/"libnew.so").read_bytes())
        output = extend(src, OLD, b"box")
        assert tags(output)[0] == [b"box",MID,b"box"] and live(output) == (79,len(pool)%256)
        print(variant, src.stat().st_size, output.stat().st_size, "call and raw index", live(src), live(output))
        bss, first_file_byte = bss_subscriber(src)
        assert live(bss) == (31,0) and first_file_byte != 0 and extend(bss,OLD,b"box") is None
        unsafe = extend(bss,OLD,b"box",bypass_bss=True)
        assert live(unsafe) == (79,first_file_byte)
        print("Extending past original zero-fill changed the first BSS byte from 0 to",first_file_byte)
        if env:
            out = root/"composed.so"
            subprocess.run(["lean","--run",driver,src,out,OLD.decode(),"box"],env=env,check=True)
            raw = out.read_bytes()
            fields, *_, actual = roots(raw,*rows(raw))
            assert actual == pool+b"box\0" and live(out) == live(output)
            assert tags(out)[0] == tags(output)[0]
            assert [spelling(actual,v) for t,v,_ in fields if t == 29] == [b"$ORIGIN"]
            print("Lean composition",variant,len(raw),"call and raw index",live(out))
            # The symbol section's string-table extent may exceed DT_STRSZ.
            widened = bytearray(src.read_bytes())
            sh, before = symbol_strings(widened)
            assert before == pool
            pack_into("<Q", widened, sh+32, len(pool)+1)
            index = len(pool)
            assert spelling(symbol_strings(widened)[1],index) == b""
            other = root/"longer-section.so"
            other.write_bytes(widened)
            assert live(other) == live(src)
            subprocess.run(["lean","--run",driver,other,out,OLD.decode(),"box"],env=env,check=True)
            assert live(out) == live(output)
            assert spelling(symbol_strings(out.read_bytes())[1],index) == b"box"
            print("Original symbol-linked pool index",index,"changed from empty to box")
    if env:
        src = alias_case(work/"A","old.so")
        out = src.with_name("overlap-result.so")
        original = src.read_bytes()
        *_, pool = roots(original,*rows(original))
        assert call_alias(src,"old.so") == (31,46)
        for name, command, accepted in [
            ("fixed", [COMMAND,"--replace-needed",OLD,"box","--output",out,src], False),
            ("archive", ["lean","--run",driver,src,out,OLD,"box"], True),
            ("upstream", [upstream(work),"--replace-needed",OLD,"box","--output",out,src], True)]:
            out.write_bytes(b"previous publication")
            result = subprocess.run(command,env=env,capture_output=True)
            assert (result.returncode == 0) == accepted and src.read_bytes() == original, (name,result.stderr)
            if accepted:
                raw = out.read_bytes()
                assert tags(out)[0] == [b"box"] and call_alias(out,"old.so") == (79,46)
                if name == "archive":
                    assert roots(raw,*rows(raw))[-1] == pool+b"box\0"
                print("Compact old.so",name,len(original),len(raw),call_alias(out,"old.so"),flush=True)
            else:
                assert out.read_bytes() == b"previous publication"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path)
    with TemporaryDirectory(prefix="elf-prefix-growth-") as temp:
        check(Path(temp), parser.parse_args().mathlib)
