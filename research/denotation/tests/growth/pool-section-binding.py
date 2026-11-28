"""Read a freshly elected .dynstr section symbol and an originally mapped byte after versioned REPLACE."""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

replay = runpy.run_path(str(Path(__file__).with_name("pool-gap-next.py")))
common, rows, rename = (replay[k] for k in ("common","rows","rename"))


def symbol(file):
    raw = file.read_bytes()
    _, sections = rows(raw)
    dynamic, = [s for _,s in sections if s[1] == 6]
    owner = dynamic[6]
    pool = sections[owner][1]
    table, = [s for _,s in sections if s[1] == 2]
    assert pool[1] == 3 and table[9] == 24
    cells = range(table[4],table[4]+table[5],table[9])
    cell, = [i for i in cells if raw[i+4]%16 == 3 and struct.unpack_from("<H",raw,i+6)[0] == owner]
    value, = struct.unpack_from("<Q",raw,cell+8)
    listing = common["run"]("readelf","-sW",file).stdout.splitlines()
    line, = [s.split() for s in listing if s.endswith(b" .dynstr") and b" SECTION " in s]
    assert int(line[1],16) == value and int(line[-2]) == owner
    return pool[3],value,cell+8


def process(file, va, expected, byte=None):
    call, answers = replay["observe"](file,va)
    assert call.returncode == 0 and answers[:2] == (expected,46), call.stderr
    if byte is not None:
        assert answers[2] == byte
    return answers[2]


def published(tool, src, name):
    out = common["published"](tool,src,rename,name)
    assert common["run"](tool,"--print-needed",out).stdout == b"box\n"
    assert b"File: box " in common["run"]("readelf","-VW",out).stdout
    return out


def check(work, previous, candidate, upstream):
    source = common["build"](work)
    common["ENV"] = common["ENV"] | {"LD_LIBRARY_PATH":str(work)}
    addr, val, field = symbol(source)
    assert addr == val == 608 and field == 65696
    # RW has equal p_filesz and p_memsz. On this 4 KiB host its last file
    # page maps the symbol field even though the word is outside the nominal LOAD.
    second, = [p for _,p in rows(source.read_bytes())[0] if p[0] == 1 and p[1] & 2]
    va = second[3]+field-second[2]
    assert second[5] == second[6] and second[2]+second[5] <= field < (second[2]+second[5]+4095)//4096*4096
    assert va == 0x200a0
    for delta in (None,0,1,2):
        src = source
        i = delta or 0
        expected = (96,2,0)[i]
        if delta is not None:
            raw = bytearray(source.read_bytes())
            replay["object_at"](raw,va+i)
            src = work/f"source-{i}"
            src.write_bytes(raw)
        process(src,va+i,31,expected)
        prior = published(previous,src,"prior")
        assert symbol(prior)[:2] == (932,608)
        process(prior,va+i,79,expected)
        if upstream:
            out = published(upstream,src,"upstream")
            dest, val, _ = symbol(out)
            assert val == dest
            print("upstream",delta,"new VA",dest,"original byte",process(out,va+i,79))
        if candidate:
            out = work/f"candidate-{delta}"
            res = subprocess.run([candidate,*rename,"--output",out,src],capture_output=True)
            printed = work/"print-and-replace"
            sentinel = b"previous destination"
            printed.write_bytes(sentinel)
            query = subprocess.run([candidate,"--print-needed",*rename,"--output",printed,src],capture_output=True)
            assert not res.stdout and query.stdout == b"libold.so\n" and query.returncode == res.returncode
            if res.returncode:
                assert res.returncode == 1 and delta in (0,1) and not out.exists(), res.stderr
                assert printed.read_bytes() == sentinel
            else:
                dest, val, _ = symbol(out)
                assert val == dest
                assert printed.read_bytes() == out.read_bytes() and symbol(printed) == symbol(out)
                assert common["run"](candidate,"--print-needed",out).stdout == b"box\n"
                assert b"File: box " in common["run"]("readelf","-VW",out).stdout
                assert common["live"](out,src,79)
                observed = process(out,va+i,79,expected if delta is not None else None)
                process(printed,va+i,79,observed)
            print("candidate",delta,"return",res.returncode)
        if delta == 0:
            # This supplies an alternative location. The ordinary RENAME on the
            # resulting intermediate cannot establish automatic choice from src.
            stage = replay["gap"]["place"](src,b"box",1120,work/"prepared")
            assert symbol(stage)[:2] == (1120,1120)
            process(stage,va,31,96)
            other = published(candidate or previous,stage,"other")
            assert symbol(other)[:2] == (1120,1120) and common["live"](other,src,79)
            process(other,va,79,96)

    # Keep the same fixed-address read while moving the declared table into a
    # disjoint copy. Its symbol no longer selects the watched file byte.
    raw = bytearray((work/"source-0").read_bytes())
    header, table = next((at,s) for at,s in rows(raw)[1] if s[1] == 2)
    new_base = (len(raw)+7)//8*8
    raw.extend(bytes(new_base-len(raw))+bytes(raw[table[4]:table[4]+table[5]]))
    struct.pack_into("<Q",raw,header+24,new_base)
    split = work/"split"
    split.write_bytes(raw)
    assert symbol(split) == (608,608,67832)
    process(split,va,31,96)
    for tag,tool in (("previous",previous),("candidate",candidate)):
        if tool:
            out = published(tool,split,"split-"+tag)
            dest, actual, site = symbol(out)
            assert site == 67832 and actual == (dest if tag == "candidate" else addr)
            assert out.read_bytes()[field:field+8] == raw[field:field+8]
            process(out,va,79,96)

    raw = bytearray(source.read_bytes())
    struct.pack_into("<Q",raw,field,609)
    interior = work/"interior"
    interior.write_bytes(raw)
    for tag,tool in (("previous",previous),("candidate",candidate),("upstream",upstream)):
        if tool:
            out = published(tool,interior,"interior-"+tag)
            dest, val, _ = symbol(out)
            assert val == {"previous":609,"candidate":dest+1,"upstream":dest}[tag]
            process(out,va,79)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous",type=Path,help="historical f17aa660e native")
    parser.add_argument("--candidate",type=Path)
    parser.add_argument("--upstream",type=Path,help="pinned patchelf 2b4b49d36")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-section-binding-") as directory:
        check(Path(directory), args.previous.resolve(), args.candidate and args.candidate.resolve(),
              args.upstream and args.upstream.resolve())
