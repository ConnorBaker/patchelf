"""Compare a section's displayed name, its stored string, and the running loader."""
import argparse
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def directories(data):
    assert data[:6] == b"\x7fELF\x02\x01", "requires a little-endian ELF64 host"
    ph, sh = struct.unpack_from("<QQ", data, 32)
    pe, pn, se, sn, ni = struct.unpack_from("<5H", data, 54)
    progs = [(p, struct.unpack_from("<II6Q", data, p)) for p in range(ph, ph+pe*pn, pe)]
    secs = [(p, struct.unpack_from("<IIQQQQIIQQ", data, p)) for p in range(sh, sh+se*sn, se)]
    names = secs[ni][1][4]
    return (next(pair for pair in progs if pair[1][0] == 3),
            {bytes(data[names+s[0]:]).split(b"\0", 1)[0]: (p, s) for p, s in secs})


GUEST = """
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <sys/auxv.h>
#include <unistd.h>
#ifdef WATCH_ORIGINAL
#include <stdio.h>
#include <stdlib.h>
#endif
__attribute__((used,section(".second"))) static const char spelling[] = OLD;
int main(int argc, char **argv) {
#ifdef WATCH_ORIGINAL
    printf("%u\\n", ((const volatile unsigned char *)spelling)[atoi(getenv("WATCH"))]);
#endif
    if (argc != 2 || unlink(argv[1])) return 10;
    void *h = dlopen(argv[1], RTLD_NOLOAD | RTLD_NOW);
    struct link_map *map;
    if (!h || dlinfo(h, RTLD_DI_LINKMAP, &map)) return 11;
    return map->l_addr != getauxval(AT_BASE);
}
"""


def check(binary, temp, counted_only, source_lean=None, kernel_at_named=False, candidate=None):
    env = os.environ | {"LC_ALL": "C"}
    host = Path("/usr/bin/true").read_bytes()
    _, seg = directories(host)[0]
    loader = Path(os.fsdecode(host[seg[2]:seg[2]+seg[5]-1])).resolve(strict=True)
    old, new = temp/"long-interpreter", temp/"ld"
    src, out, corrected, shared = [temp/k for k in ("source", "out", "corrected", "shared")]
    subprocess.run(["/usr/bin/cc", "-x", "c", "-Os", "-s", "-Wl,--build-id=none",
                    *(["-DWATCH_ORIGINAL"] if kernel_at_named else []),
                    "-Wl,--dynamic-linker="+str(old), "-DOLD="+json.dumps(str(old)),
                    "-o", src, "-", "-ldl"], input=GUEST.encode(), check=True, env=env)
    data = bytearray(src.read_bytes())
    (p, _), sec = directories(data)
    second, loc = sec[b".second"]
    named, label = sec[b".interp"]
    assert loc[4] != label[4] and data[loc[4]:loc[4]+loc[5]] == os.fsencode(old)+b"\0"
    # The linker allocated this storage in a LOAD. PT_INTERP now owns its bytes.
    struct.pack_into("<5Q", data, p+8, loc[4], loc[3], loc[3], loc[5], loc[5])
    struct.pack_into("<Q", data, second+32, 0)
    src.write_bytes(data)

    def observe(file, path, watch=None, eager=False):
        path.symlink_to(loader)
        guest_env = env if watch is None else env | {"WATCH":str(watch)}
        if eager:
            guest_env = guest_env | {"LD_BIND_NOW":"1"}
        proc = subprocess.run([file,path],check=True,env=guest_env,capture_output=watch is not None)
        if watch is not None:
            assert proc.stdout == f"{data[loc[4]+watch]}\n".encode()
        assert not path.exists()
        try:
            subprocess.run([file, path], check=True, env=env)
        except FileNotFoundError:
            pass
        else:
            raise AssertionError("kernel opened a withdrawn interpreter")
        printed = subprocess.check_output([binary, "--print-interpreter", file], env=env).rstrip(b"\n")
        dump = subprocess.check_output(["/usr/bin/readelf", "-p", ".interp", file], env=env)
        stored, = re.findall(rb"^\s*\[\s*0\]\s+([^\n]*)", dump, re.M)
        assert printed == os.fsencode(path)
        return stored

    if kernel_at_named:
        assert source_lean, "--kernel-at-named requires the archived --source-lean"
        # .comment owns the file bytes of .interp.sh_offset; the guest's independently
        # compiled spelling[] addresses remain inside the original PT_INTERP payload.
        comment = sec[b".comment"][0]
        struct.pack_into("<4Q",data,comment+8,0,0,named+24,8)
        struct.pack_into("<QQ",data,comment+48,1,0)
        phoff = struct.unpack_from("<Q",data,32)[0]
        stride,count = struct.unpack_from("<HH",data,54)
        vendor = next(i for i in range(phoff,phoff+stride*count,stride)
                      if struct.unpack_from("<I",data,i)[0]==0x6474e550)
        target = os.fsencode(new)+bytes(1)
        base_word = data[named+24:named+32]
        def verify(file,path,j):
            file.chmod(0o755)
            b = file.read_bytes()
            _,ss = directories(b)
            assert ss[b".interp"][1][4] == label[4]
            spans = sorted((s[4],s[4]+s[5]) for _,s in ss.values() if s[1]!=8 and s[5])
            assert all(a[1]<=b[0] for a,b in zip(spans,spans[1:]))
            assert b[named+24:named+32] == base_word
            hexes = re.search(rb"0x[0-9a-f]+\s+([0-9a-f]{8} [0-9a-f]{8})",
                              subprocess.check_output(["readelf","-x",".comment",file]))
            assert hexes and bytes.fromhex(hexes[1].decode()) == base_word
            for eager in (False,True):
                assert observe(file,path,j,eager) == os.fsencode(path)
        for j in (len(target)-1,len(target)):
            struct.pack_into("<II6Q",data,vendor,0x6f123456,4,loc[4]+j,loc[3]+j,loc[3]+j,1,1,1)
            src.write_bytes(data)
            verify(src,old,j)
            fixed = temp/("existing"+str(j))
            answer = subprocess.check_output([source_lean,"--run",Path(__file__).with_name("PathOccurrenceCheck.lean").resolve(),
                                               src,new,fixed])
            conflict = j==len(target)-1
            assert answer.strip() == (b"[false, false]" if conflict else b"[true, false]")
            assert fixed.exists() == (not conflict)
            if fixed.exists(): verify(fixed,new,j)
            rep = bytearray(data)
            rep[label[4]:label[4]+len(target)] = target
            struct.pack_into("<3Q",rep,p+8,label[4],label[3],label[3])
            struct.pack_into("<Q",rep,named+32,len(target))
            corrected.write_bytes(rep)
            verify(corrected,new,j)
            if candidate:
                outputs = []
                for display in ([],["--print-interpreter"]):
                    reply = subprocess.run([candidate,*display,"--set-interpreter",new,"--output",out,src],
                                           env=env,capture_output=True,check=True)
                    assert reply.stdout == (os.fsencode(old)+b"\n" if display else b"")
                    verify(out,new,j)
                    outputs.append(out.read_bytes())
                assert outputs[0]==outputs[1]
            print("nominal byte",j,"=",data[loc[4]+j],"offset",loc[4],"named",label[4],"old offers",answer.strip())
        if candidate:
            # Hold both file offsets while changing only the declared section's byte count.
            struct.pack_into("<QQ",data,named+8,label[2] & ~2,0)
            struct.pack_into("<4Q",data,second+8,0,0,p+8,8)
            struct.pack_into("<QQ",data,second+48,1,0)
            sym = sec[b".dynsym"][1]
            cell = next(i for i in range(sym[4],sym[4]+sym[5],sym[9]) if data[i+4] % 16 == 3)
            sht = struct.unpack_from("<Q",data,40)[0]
            index = (named-sht)//64
            for cursor in (None,len(target),label[5]-1):
                control = bytearray(data)
                if cursor is not None:
                    struct.pack_into("<HQ",control,cell+6,index,cursor)
                src.write_bytes(control)
                verify(src,old,j)
                out.write_bytes(b"prior")
                reply = subprocess.run([candidate,"--set-interpreter",new,"--output",out,src],capture_output=True,env=env)
                if cursor is not None and cursor > len(target):
                    assert reply.returncode and out.read_bytes() == b"prior"
                else:
                    assert reply.returncode == 0, reply.stderr
                    verify(out,new,j)
                    assert out.read_bytes()[cell:cell+24] == control[cell:cell+24]
                print("stationary unallocated section cursor",cursor,"exit",reply.returncode)
        return

    assert observe(src, old) == os.fsencode(old)
    if source_lean:
        probe = Path(__file__).resolve().with_name("PathOccurrenceCheck.lean")

        def run(source, name, destination, admitted):
            answer = subprocess.check_output([source_lean, "--run", probe, source, name, destination])
            assert answer.strip() == admitted, answer
            destination.chmod(0o755)
            assert observe(destination, name) == os.fsencode(name)
            if candidate:
                ordinary = temp / "ordinary"
                subprocess.run([candidate, "--set-interpreter", name, "--output", ordinary, source],
                               check=True, env=env)
                ordinary.chmod(0o755)
                assert observe(ordinary, name) == os.fsencode(name)

        run(src, new, out, b"[true, true]")
        # At the stationary original origin the newer binder can grow the named
        # extent through available source bytes, even with Linux's old extent.
        run(out, old, corrected, b"[true, true]" if candidate else b"[false, true]")
        # Retain each original offset word as an independent raw file section.
        pinned = bytearray(data)
        for shdr, offset in ((sec[b".comment"][0], named+24), (second, p+8)):
            struct.pack_into("<Q", pinned, shdr+8, 0)
            struct.pack_into("<3Q", pinned, shdr+16, 0, offset, 8)
        src.write_bytes(pinned)
        run(src, new, shared, b"[true, false]")
        # Retain the former named 'n' as a separate original program payload.
        phoff = struct.unpack_from("<Q", data, 32)[0]
        stride, count = struct.unpack_from("<HH", data, 54)
        row = next(i for i in range(phoff, phoff+stride*count, stride)
                   if struct.unpack_from("<I", data, i)[0] == 0x6474e550)
        i = len(os.fsencode(new))
        assert data[label[4]+i] == ord("n")
        struct.pack_into("<II6Q", data, row, 0x6f123456, 4, label[4]+i, label[3]+i, label[3]+i, 1, 1, 1)
        src.write_bytes(data)
        run(src, new, shared, b"[false, true]")
        assert shared.read_bytes()[label[4]+i] == ord("n")
        print("source branch restored the longer name and selected opposite layouts for the two grants")
        return
    subprocess.run([binary, "--set-interpreter", new, "--output", out, src], check=True, env=env)
    out.chmod(0o755)
    actual = observe(out, new)
    b = bytearray(out.read_bytes())
    (_, interp), sections = directories(b)
    sh, s = sections[b".interp"]
    assert sh == named and s[5] == len(os.fsencode(new))+1
    last = s[4]+s[5]-1
    assert b[last] == (ord("n") if counted_only else 0)
    assert actual == os.fsencode(new)+(b"n" if counted_only else b"")
    print("trial named final byte", b[last], "section suffix", actual[len(os.fsencode(new)):])
    fixed = b.copy()
    fixed[last] = 0
    corrected.write_bytes(fixed)
    corrected.chmod(0o755)
    assert observe(corrected, new) == os.fsencode(new)
    # A different equation solution keeps the original last byte at its address.
    assert b[interp[2]:interp[2]+s[5]] == os.fsencode(new)+b"\0"
    original_end = label[4]+s[5]-1
    assert data[original_end] == ord("n") and original_end == last
    b[original_end] = data[original_end]
    struct.pack_into("<QQ", b, sh+16, interp[3], interp[2])
    shared.write_bytes(b)
    shared.chmod(0o755)
    assert observe(shared, new) == os.fsencode(new)
    print("one-byte correction and shared named/nominal spelling each passed the three consumers")

    # Ask the same ordinary editor to grow the count back on its own result.
    # Linux has reserved the old length, but the now-short named row limits this search.
    restored = temp/"regrown"
    sentinel = b"previous published file"
    restored.write_bytes(sentinel)
    refused = subprocess.run([binary, "--set-interpreter", old, "--output", restored, out],
                             env=env, capture_output=True)
    assert refused.returncode and restored.read_bytes() == sentinel
    original_wire = os.fsencode(old)+b"\0"
    for file in (out, shared):
        b = bytearray(file.read_bytes())
        (_, phdr), sections = directories(b)
        sh, current = sections[b".interp"]
        assert current[5] < len(original_wire) == phdr[5] and phdr[3] == loc[3]
        former_named = bytes(b[label[4]:label[4]+label[5]])
        # Restore the request at its existing nominal and mapped backing; the named
        # section can independently select that same backing at the longer bound.
        b[phdr[2]:phdr[2]+phdr[5]] = original_wire
        struct.pack_into("<3Q", b, sh+16, phdr[3], phdr[2], len(original_wire))
        restored.write_bytes(b)
        restored.chmod(0o755)
        assert b[label[4]:label[4]+label[5]] == former_named
        assert observe(restored, old) == os.fsencode(old)
    print("ordinary regrowth refused, original-width section rebinding ran and kept the original mapped name bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--counted-only", action="store_true",
                        help="verify the historical trial whose section ends in 'n'")
    parser.add_argument("--source-lean", type=Path, help="exercise the patched source in its Lean environment")
    parser.add_argument("--kernel-at-named",action="store_true",
                        help="retain a compiled read in the original nominal copy and pin the named section offset")
    parser.add_argument("--candidate",type=lambda p:Path(p).resolve(),help="normal kernel-at-named setter to exercise")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="i", dir="/tmp") as t:
        check(args.binary.resolve(), Path(t), args.counted_only, args.source_lean, args.kernel_at_named, args.candidate)
