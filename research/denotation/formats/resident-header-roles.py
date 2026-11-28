"""Exercise the resident mapped-name and existing stack-marker search at its ordinary argv."""
import argparse
import importlib.util
import os
from pathlib import Path
import struct
import subprocess

source = Path(__file__).with_name("joint-stack-interpreter.py")
spec = importlib.util.spec_from_file_location("joint", source)
joint = importlib.util.module_from_spec(spec)
spec.loader.exec_module(joint)


def check(binary, python, selected, broad):
    src = bytearray(python.read_bytes())
    assert src[:6] == b"\x7fELF\x02\x01"
    ph, sh = struct.unpack_from("<QQ", src, 32)
    pe, pn, se, sn, ni = struct.unpack_from("<HHHHH", src, 54)
    rows = [(r, struct.unpack_from("<II6Q", src, r)) for r in range(ph, ph + pe * pn, pe)]
    (ip, (_, _, off, nominal, _, size, _, _)), = [r for r in rows if r[1][0] == 3]
    (marker, _), = [r for r in rows if r[1][0] == 0x6474e551]
    low = marker + 4
    mapping, = [p for _, p in rows if p[0] == 1 and p[1] & 4 and p[2] <= low < p[2] + p[5]]
    alias = mapping[3] + low - mapping[2]
    path = bytes(src[off:off + size - 1])
    stable = bytes(src)
    struct.pack_into("<Q", src, ip + 16, alias)
    def guest(b):
        with joint.memfile(b) as (fd, file):
            return subprocess.run([file, "-I", "-B", "-c", joint.GUEST], pass_fds=(fd,),
                env=os.environ | {"EXPECTED_INTERPRETER": os.fsdecode(path),
                                  "PYTHONHOME": str(python.resolve().parents[1])},
                check=True, capture_output=True).stdout.strip()
    def edit(data, args, out=b"", accept=True):
        p, b = joint.run(binary, data, args, True)
        assert (p.returncode == 0) == accept and p.stdout == out, (args, p.returncode, p.stdout, p.stderr)
        if not accept:
            assert b == b"sentinel"
        return b
    args = ["--set-interpreter", path]
    mark = ["--set-execstack"]
    clear = ["--clear-execstack"]
    assert guest(src) == b"100 rw-p"
    assert edit(stable, args) == stable and edit(src, clear) == src
    assert edit(src, args) == stable and guest(stable) == b"001 rw-p"
    both = edit(src, args + mark)
    expected = bytearray(stable)
    expected[low] |= 1
    assert both == expected and guest(both) == b"001 rwxp"
    assert edit(src, mark + args) == both
    assert edit(src, ["--print-interpreter", *mark, *args], path+b"\n") == both
    assert edit(src, ["--print-execstack", *mark, *args], b"execstack: -\n") == stable
    assert edit(src, ["--print-interpreter", "--print-execstack", *mark],
                path+b"\nexecstack: -\n") == src
    assert edit(src, mark + clear) == src and edit(src, clear + mark) == src
    assert edit(both, args + mark) == both
    assert edit(src, ["--print-interpreter", "--set-interpreter", path+b".missing"], path+b"\n", False) == b"sentinel"
    if selected is not None:
        for request in (args, mark, args+mark):
            prior, previous = joint.run(selected, src, request, True)
            assert prior.returncode and previous == b"sentinel"
            changed, previous = joint.run(binary, src, request+["--add-debug-tag"], True)
            assert changed.returncode and previous == b"sentinel"
            header = edit(src, request)
            after, tagged = joint.run(selected, header, ["--add-debug-tag"], True)
            assert not after.returncode and tagged == header
    if broad is not None:
        p, previous = joint.run(broad,src,mark,True)
        assert not p.returncode and guest(previous) == b"010 rwxp"
        for request in (args, args+mark):
            p, previous = joint.run(broad,src,request,True)
            assert p.returncode and previous == b"sentinel"
    one = edit(src, mark)
    chosen, = struct.unpack_from("<Q", one, ip+16)
    assert chosen not in (alias, nominal) and guest(one) == b"100 rwxp"
    assert edit(one, mark) == one
    print(f"original VA {alias:#x}, named/nominal {nominal:#x}, retained alias VA {chosen:#x}")

    bad = bytearray(src)
    struct.pack_into("<Q", bad, 40, len(bad)+1)
    assert edit(bad, ["--print-execstack"], b"execstack: -\n") == bad
    edit(bad, ["--print-interpreter"], accept=False)

    sections = [struct.unpack_from("<IIQQQQIIQQ", src, sh+se*i) for i in range(sn)]
    strings = sections[ni][4]
    row, = [sh+se*i for i,s in enumerate(sections) if
            src[strings+s[0]:].split(b"\0",1)[0] == b".gnu_debuglink"]
    for delta in [0, 1]:
        held = bytearray(src)
        struct.pack_into("<QQ", held, row+24, low+delta, 1)
        assert guest(held) == b"100 rw-p"
        result = edit(held, args+mark, accept=bool(delta))
        if delta:
            assert result[low+delta] == held[low+delta] and guest(result) == b"001 rwxp"
        else:
            assert edit(held,args)[low] == 6

    early, = [r for r,p in rows if p[0] == 0x6474e550]
    assert early < marker
    duplicate = bytearray(src)
    struct.pack_into("<II",duplicate,early,0x6474e551,7)
    assert edit(duplicate, ["--print-execstack"], b"execstack: X\n") == duplicate
    assert guest(duplicate) == b"100 rw-p"
    assert guest(edit(duplicate,mark+args)) == b"001 rwxp"
    cleared = edit(duplicate,clear)
    assert cleared[early+4] == cleared[low] == 6 and guest(cleared) == b"100 rw-p"
    print("repeats, passive/exclusive stdout, two marker ordinals, malformed SHT query, and held low/neighbor passed")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("--python", type=Path, default=Path("/usr/bin/python3.12"))
    cli.add_argument("--selected", type=Path)
    cli.add_argument("--broad", type=Path)
    args = cli.parse_args()
    check(args.binary.resolve(), args.python, args.selected, args.broad)
