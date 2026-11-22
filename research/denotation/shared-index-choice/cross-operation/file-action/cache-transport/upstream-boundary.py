"""Compare cache retention, original object values and string readers on real package commands."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CACHE = runpy.run_path(str(HERE.parent / "cache-control.py"))
CPP_SHA = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
NATIVE_SHA = "fcecbbb90c6d4bfa78cd845ff32135946fcaf1134fa868054aee15e349e42fd8"
from native import digest, fixtures, loader


def first_needed(data):
    """Reopen the first dependency in the section-linked and PT_DYNAMIC tables."""
    _, sections, labels = CACHE["sections"](data)
    phoff, = struct.unpack_from("<Q", data, 32)
    width, count = struct.unpack_from("<HH", data, 54)
    assert width == 56
    programs = list(struct.iter_unpack("<IIQQQQQQ", data[phoff:phoff+count*width]))
    def tags(offset, size):
        result = {}
        for tag, value in struct.iter_unpack("<QQ", data[offset:offset+size]):
            if tag == 0:
                return result
            result.setdefault(tag, value)
        raise ValueError("unterminated DYNAMIC")
    def name(base, length, index):
        if index >= length:
            return None
        return data[base+index:data.index(0, base+index, base+length)]
    table, = [row for row in programs if row[0] == 2]
    runtime = tags(table[2], table[5])
    load, = [row for row in programs if row[0] == 1 and row[3] <= runtime[5]
             and runtime[5]+runtime[10] <= row[3]+row[5]]
    section = sections[labels.index(b".dynamic")]
    linked = tags(section[4], section[5])
    pool = sections[section[6]]
    return (name(load[2]+runtime[5]-load[3],runtime[10],runtime[1]), name(pool[4],pool[5],linked[1]))


def run(cpp, lean):
    repo = Path(sp.check_output(["git","-C", HERE,"rev-parse","--show-toplevel"],text=True).strip())
    archive = Path.home() / ".cache/patchelf-research/verified-native" / NATIVE_SHA / "patchelf.zst"
    assert digest(cpp.read_bytes()) == CPP_SHA
    options = {
        "suffix": ["libboth.so", "both.so", "libother.so", "other.so"],
        "changed": ["libboth.so", "libboth.so:x", "libother.so", "libother.so:x"],
        "absent": ["no-such-original.so", "new.so"],
    }
    with tempfile.TemporaryDirectory(prefix="patchelf-cache-boundary-") as temp:
        root = Path(temp)
        native = root / "native"
        sp.run(["zstd", "-dq", archive, "-o", native], check=True)
        native.chmod(0o700)
        assert digest(native.read_bytes()) == NATIVE_SHA
        fixtures(repo, root)
        os.link(root/"libboth.so",root/"both.so")
        cached = root/"late"
        sp.run([native,"--build-resolution-cache","--output",cached,root/"watch"],check=True)
        (root/"early").write_bytes(CACHE["permute"](cached.read_bytes()))
        for src in [cached,root/"early"]:
            original = src.read_bytes()
            assert first_needed(original) == (b"libboth.so",b"libother.so")
            _, rows, labels = CACHE["sections"](original)
            note = labels.index(b".note.nixos.ldcache")
            start, size = rows[note][4:6]
            payload = original[start:start+size]
            assert size == 68 and payload.count(b"?libboth.so") == 2
            clients = [("master", [cpp]), ("native", [native])]
            if lean:
                clients.extend([("plain", [lean, "--run", HERE.parent/"FileRun.lean", "--"]),
                                ("row47", [lean, "--run", HERE.parent/"FileRun.lean", "25:47", "--"]),
                                ("row50", [lean, "--run", HERE.parent/"FileRun.lean", "25:50", "--"])])
            for client, command in clients:
                for op, names in options.items():
                    args = [arg for old,new in zip(names[::2],names[1::2]) for arg in ("--replace-needed",old,new)]
                    out = root/"published"
                    out.write_bytes(b"untouched")
                    cli = sp.run([*command,*args,"--output",out,src],capture_output=True,text=True)
                    data = out.read_bytes()
                    assert src.read_bytes() == original
                    if client == "row50" and op == "suffix":
                        # This fixture supplies no common suffix encoding with an unchanged low byte.
                        assert cli.returncode == 1 and data == b"untouched", (cli, data[:8])
                        print(src.name,client,op,"refused",cli.stderr.strip())
                        continue
                    assert cli.returncode == 0 and not cli.stderr and not cli.stdout, (client,op,cli)
                    after, table, objects = CACHE["observe"](out)
                    values = [obj[-1] for obj in objects]
                    if op == "changed":
                        assert after is None and not any(data[start:start+size]) and payload not in data
                        expected = 32 if client == "master" else 200 if client == "row50" else 224
                        assert values == [200, expected], (client, values)
                    else:
                        assert after == note and data[start:start+size] == payload and data.count(payload) == 1
                        assert values == [200, 203 if op == "suffix" else 200]
                        if op == "absent":
                            assert data == original
                    decoded = first_needed(data)
                    if client == "master" and op == "changed":
                        assert decoded == (b"libboth.so:x", None)
                    else:
                        assert decoded == tuple(x.encode() for x in
                            (("libboth.so", "libother.so") if op == "absent" else (names[1],names[3])))
                    loader(out)
                    print(src.name,client,op,after,table,values,decoded,digest(data))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("cpp",type=Path)
    cli.add_argument("--lean",type=Path)
    args = cli.parse_args()
    run(args.cpp,args.lean)
