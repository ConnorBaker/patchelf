"""Check literal and pointer observations on GNU-linked AArch64 DSOs."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", required=True, type=Path)
parser.add_argument("--editor", required=True, type=Path)
parser.add_argument("--work", required=True, type=Path)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir()
lean = args.lean.resolve()

def call(*argv):
    return subprocess.check_output(argv, cwd=work, text=True)

def observe(file):
    literal, anchor, dynamic, paths = map(int, call(work / "observer", file).split())
    return dict(literal=literal, anchor=anchor, dynamic=dynamic, paths=paths)

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

call("as", HERE / "client.s", "-o", "client.o")
call("cc", "-Wall", "-Wextra", "-Werror", HERE / "observe.c", "-ldl", "-o", "observer")
script = call("ld", "-shared", "--verbose").split("==================================================")[1]
original_got = "{ *(.got) *(.igot) }"
assert script.count(original_got) == 1

def link(name, literal, strip):
    custom = "{ PROVIDE_HIDDEN(marker = .); QUAD(%d); *(.got) *(.igot) }" % literal
    (work / "custom.lds").write_text(script.replace(original_got, custom))
    src = work / (name + ".so")
    call("ld", "-shared", *(["-s"] if strip else []), "--hash-style=sysv",
         "-rpath", "/old", "-T", "custom.lds", "-o", src, "client.o")
    return src

seed = link("seed", 12345, False)
addr = observe(seed)["dynamic"]
report = {}
for strip in (False, True):
    for label, literal in (("match", addr), ("adjacent", addr+1)):
        name = label + ("-stripped" if strip else "-symbols")
        src = link(name, literal, strip)
        before = observe(src)
        assert before == dict(literal=literal, anchor=addr, dynamic=addr, paths=1)
        raw = src.read_bytes()
        index, entsize, count, strings_index = (struct.unpack_from(f, raw, pos)[0]
            for f, pos in [("<Q",40),("<H",58),("<H",60),("<H",62)])
        sections = [struct.unpack_from("<IIQQQQIIQQ",raw,index+i*entsize) for i in range(count)]
        assert any(row[1] == 2 for row in sections) != strip
        names = sections[strings_index][4]
        [got] = [row for row in sections if raw[names+row[0]:raw.index(0,names+row[0])] == b".got"]
        assert struct.unpack_from("<QQ",raw,got[4]) == (literal,addr)
        out = work / (name + ".advance.so")
        call(lean, "--run", HERE / "Advance.lean", src, out)
        after = observe(out)
        assert after["dynamic"] == addr+16 and after["paths"] == 0
        # Realization witness uses the original linker's two distinct assignments.
        corrected = bytearray(out.read_bytes())
        struct.pack_into("<QQ",corrected,got[4],literal,after["dynamic"])
        witness = work / (name + ".designated.so")
        witness.write_bytes(corrected)
        retained = observe(witness)
        assert retained == dict(literal=literal, anchor=addr+16, dynamic=addr+16, paths=0)
        assert src.read_bytes() == raw
        report[name] = dict(source=digest(src), emitted=digest(out), designated=digest(witness),
                            original=before, actual=after, witness=retained)
        # A single opaque reader retains the leading tag byte. This forces a
        # different ordinary placement while keeping the ELF loadable.
        phoff = struct.unpack_from("<Q", raw, 32)[0]
        step, nph = struct.unpack_from("<HH", raw, 54)
        programs = [(at, struct.unpack_from("<II6Q", raw, at))
                    for at in range(phoff, phoff+step*nph, step)]
        [dynamic] = [row for _, row in programs if row[0] == 2]
        [slot] = [at for at, row in programs if row[0] == 0x6474e551]
        guarded = bytearray(raw)
        struct.pack_into("<II6Q", guarded, slot, 0x60000042, 4, dynamic[2],
                         dynamic[3], dynamic[3], 1, 1, 1)
        enclosed = work / (name + ".guarded.so")
        enclosed.write_bytes(guarded)
        for mode, original in [("plain", src), ("opaque", enclosed)]:
            assert observe(original) == before
            target = work / (name + "." + mode + ".normal.so")
            target.write_bytes(b"untouched")
            call(args.editor.resolve(), "--remove-rpath", "--output", target, original)
            seen = observe(target)
            assert seen["paths"] == 0
            if mode == "plain":
                assert seen == dict(before, paths=0)
            else:
                assert seen == after
            report[name][mode] = dict(source=digest(original), target=digest(target), actual=seen)
print(json.dumps(report, indent=2))
