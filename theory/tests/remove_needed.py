"""Remove an unused NEEDED row on a linked package and observe the original debugger cell."""
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import subprocess

from needed_version import upstream
from replacement_command import COMMAND, path
from table_extent import ENV, READERS, THEORY, run, tags

DROP = b"libfoo.so"


def package(root):
    root.mkdir()
    lib = root / DROP.decode()
    run("cc", "-nostdlib", "-shared", "-fPIC", "-Wl,-soname,libfoo.so", "-x", "c", "-", "-o", lib,
        input=b"int unused(void){return 71;}")
    src = root/"main"
    run("cc", "-fPIE", "-pie", "-fno-stack-protector", "-rdynamic", "-Wl,-rpath,$ORIGIN,--no-as-needed,--spare-dynamic-tags=5",
        "-x", "c", "-", "-L"+str(root), "-lfoo", "-Wl,--as-needed", "-o", src, input=b"""
#include <dlfcn.h>
#include <elf.h>
#include <stdio.h>
#include <string.h>
unsigned long watched = 91;
extern Elf64_Dyn _DYNAMIC[];
int main(int argc, char **argv) {
    const void *p = dlsym(0,"watched");
    if (!p) return 95;
    unsigned long value;
    memcpy(&value,p,sizeof value);
    if (argc == 1) printf("word %lu\\n",value);
    else {
        unsigned long last = 0;
        for (const Elf64_Dyn *d = _DYNAMIC; d->d_tag; ++d)
            if (d->d_tag == DT_DEBUG) last = d->d_un.d_ptr;
        if (!last) return 96;
        printf("is last debugger pointer: %d\\n",value == last);
    }
}
""")
    assert tags(src)[0] == [DROP,b"libc.so.6"] and run(src).stdout == b"word 91\n"
    return src, lib


def geometry(raw):
    ps, ss = READERS["rows"](raw)
    ds, = [s for _,s in ss if s[1] == 6]
    fields = READERS["roots"](raw,ps,ss)[0]
    return ss, ds, fields, fields[-1][2]+8


def subscriber(src, offset):
    """The last active DEBUG pointer and its neighbor are both zero in the file."""
    raw = bytearray(src.read_bytes())
    ss, ds, fields, end = geometry(raw)
    debug, = [at-8 for tag,_,at in fields if tag == 21]
    assert raw[end:end+48] == bytes(48)
    raw[end:end+16] = raw[debug:debug+16]
    target = end+8+offset
    dyn_index, = [i for i,(_,s) in enumerate(ss) if s == ds]
    matches = 0
    for _,sym in ss:
        if sym[1] not in (2,11):
            continue
        names = ss[sym[6]][1]
        for at in range(sym[4],sym[4]+sym[5],24):
            idx,info,_,_,_,size = struct.unpack_from("<IBBHQQ",raw,at)
            if READERS["spelling"](raw,names[4]+idx) == b"watched":
                assert info == 0x11 and size == 8
                struct.pack_into("<HQ",raw,at+6,dyn_index,ds[3]+target-ds[4])
                matches += 1
    assert matches == 2
    file = src.with_name("watch-"+str(offset))
    file.write_bytes(raw)
    file.chmod(0o755)
    return file,target


def watched_address(file):
    return next(row.split()[0] for row in run("nm","-D",file).stdout.splitlines() if row.endswith(b" watched"))


def runtime_subscriber(src, view):
    """Only the mapped symbol describes the subscription; vary its section reader."""
    file, _ = subscriber(src,16 if view == "complete" else 0)
    raw, ordinary = bytearray(file.read_bytes()), src.read_bytes()
    sections, _, _, _ = geometry(raw)
    for base, s in sections:
        begin, end = s[4], s[4]+s[5]
        if s[1] == 2:
            raw[begin:end] = ordinary[begin:end]
        if s[1] == 11 and view == "other-origin":
            struct.pack_into("<Q",raw,base+24,len(raw))
            raw.extend(ordinary[begin:end])
        if s[1] == 11 and view == "short":
            watched, = [p for p in range(begin,end,24) if raw[p:p+24] != ordinary[p:p+24]]
            struct.pack_into("<Q",raw,base+32,watched-begin)
    file.write_bytes(raw)
    return file


def duplicates(src):
    raw = bytearray(src.read_bytes())
    _, _, fields, end = geometry(raw)
    slot = next(at-8 for tag,_,at in fields if tag == 1)
    row = raw[slot:slot+16]
    assert raw[end:end+48] == bytes(48)
    raw[end:end+16] = row                     # Second active occurrence.
    raw[end+24] = 0xa5                        # Ignored payload of the genuine terminator.
    raw[end+32:end+48] = row                  # Inactive occurrence following that terminator.
    file = src.with_name("duplicate")
    file.write_bytes(raw)
    file.chmod(0o755)
    return file, end+16


def exercise(tool, root, cache_tool, reference=False):
    src, lib = package(root)
    out = root/"out"
    def edit(source, *opts, ok=True):
        before = source.read_bytes()
        out.write_bytes(b"prior publication")
        out.chmod(0o755)
        p = subprocess.run([tool,*opts,"--output",out,source],env=ENV,capture_output=True)
        assert source.read_bytes() == before and (p.returncode == 0) == ok, (tool,source,p.stderr)
        if not ok:
            assert out.read_bytes() == b"prior publication"
        return p.stdout
    remove = ["--remove-needed",DROP]
    live = b"word 91\n"
    original = b"libfoo.so\nlibc.so.6\n"
    versions = run("readelf","-VW",src).stdout
    assert b"File: libc.so.6" in versions
    assert edit(src,*remove) == b""
    result = out.read_bytes()
    for opts in [["--print-needed",*remove],[*remove,"--print-needed"],
                 ["--print-needed","--replace-needed",DROP,b"other",*remove],
                 [*remove,"--replace-needed",DROP,b"other","--print-needed"]]:
        assert edit(src,*opts) == original and out.read_bytes() == result
    operand = root/"operand"
    at_file = f"@{operand}"
    assert edit(src,"--print-needed","--remove-needed",at_file,ok=False) == b""
    operand.write_bytes(DROP+b"\n")
    assert edit(src,"--remove-needed",at_file) == b"" and out.read_bytes() == src.read_bytes()
    operand.write_bytes(DROP)
    assert edit(src,"--remove-needed",at_file,"--print-needed") == original and out.read_bytes() == result
    if not reference:
        # Same-size publication cannot hold a single terminated name longer than the source.
        too_long = b"Z"*src.stat().st_size
        assert edit(src,*remove,"--replace-needed","libc.so.6",too_long,"--print-needed",ok=False) == original
        assert edit(src,*remove) == b"" and out.read_bytes() == result
    assert tags(out)[0] == [b"libc.so.6"] and path(out) == path(src) == [b"$ORIGIN"]
    assert run("readelf","-VW",out).stdout == versions
    assert run(out).stdout == run(src).stdout == live
    lib.rename(root/"withdrawn")
    missing = subprocess.run([src],env=ENV,capture_output=True)
    assert missing.returncode == 127 and DROP in missing.stderr and run(out).stdout == live
    (root/"withdrawn").rename(lib)
    dup, term = duplicates(src)
    assert edit(dup,"--print-needed",*remove) == original+DROP+b"\n"
    assert tags(out)[0] == [b"libc.so.6"] and run(out).stdout == live
    if reference:
        assert out.read_bytes()[term-32:term] == bytes(32)
        assert out.read_bytes()[term:term+32] == dup.read_bytes()[term:term+32]
    assert edit(dup,"--remove-needed","missing") == b"" and out.read_bytes() == dup.read_bytes()
    for offset in (0,16):
        observed, cell = subscriber(src,offset)
        if not reference:
            witness = subprocess.run(["lake","env","lean","--run","tests/RemovalSource.lean",observed,DROP],
                                     env=ENV,cwd=THEORY,capture_output=True)
            assert witness.returncode == (0 if offset else 1), witness.stderr
        before = run(observed,"debug").stdout
        assert before == b"is last debugger pointer: " + (b"0\n" if offset else b"1\n")
        if reference or offset:
            assert edit(observed,*remove) == b"" and out.read_bytes()[cell:cell+8] == bytes(8)
            # Resolve the same declared address in both files before comparing startup values.
            assert watched_address(out) == watched_address(observed)
            after = run(out,"debug").stdout
            assert after == b"is last debugger pointer: 0\n" and tags(out)[0] == [b"libc.so.6"]
        else:
            assert edit(observed,"--print-needed",*remove,ok=False) == original

    # A terminal row ends the loader scan. Its operand can still belong to a program reader.
    for held in (0,77):
        observed, cell = subscriber(src,0)
        raw = bytearray(observed.read_bytes())
        struct.pack_into("<QQ",raw,cell-8,24,held)            # Last active DT_BIND_NOW.
        struct.pack_into("<Q",raw,cell+16,165)                # Original DT_NULL operand.
        observed.write_bytes(raw)
        wanted = f"word {held}\n".encode()
        assert run(observed).stdout == wanted
        assert edit(observed,*remove) == b"" and tags(out)[0] == [b"libc.so.6"]
        assert watched_address(out) == watched_address(observed)
        assert run(out).stdout == (b"word 0\n" if reference else wanted)
        if reference:
            altered = bytearray(out.read_bytes())
            assert struct.unpack_from("<QQ",altered,cell-8) == (0,0)
            for value in (165,held):
                struct.pack_into("<Q",altered,cell,value)
                out.write_bytes(altered)
                assert tags(out)[0] == [b"libc.so.6"] and run(out).stdout == f"word {value}\n".encode()

    for view in ["complete","other-origin","short"]:
        file = runtime_subscriber(src,view)
        expected = b"is last debugger pointer: " + (b"0\n" if view == "complete" else b"1\n")
        assert run(file,"debug").stdout == expected
        success = reference or view == "complete"
        assert edit(file,"--print-needed",*remove,ok=success) == original
        if success:
            assert tags(out)[0] == [b"libc.so.6"] and run(out,"debug").stdout == b"is last debugger pointer: 0\n"

    cached = root/"cached"
    run(cache_tool,"--build-resolution-cache","--output",cached,src)
    note = b".note.nixos.ldcache"
    assert note in run("readelf","-SW",cached).stdout and run(cached).stdout == live
    assert edit(cached,"--remove-needed","absent.so") == b"" and out.read_bytes() == cached.read_bytes()
    if not reference:
        run("lake","env","lean","--run","tests/RemovalSource.lean","--cached",cached,DROP,cwd=THEORY)
    assert edit(cached,"--print-needed",*remove) == original
    assert note not in run("readelf","-SW",out).stdout and path(out) == path(cached)
    assert run(out).stdout == live and tags(out)[0] == [b"libc.so.6"]


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-remove-") as temp:
        work = Path(temp)
        reference = upstream(work)
        exercise(reference,work/"reference",reference,reference=True)
        exercise(COMMAND,work/"lean",reference)
