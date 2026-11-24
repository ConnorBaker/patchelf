"""GNU AArch64 ELF RUNPATH, original file readers and a PC-relative linked read."""
from pathlib import Path
import hashlib
import os
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
OLD = "$ORIGIN/original-long-provider"
NEW = "$ORIGIN/new"
RUN = "import ctypes,sys;l=ctypes.CDLL(sys.argv[1]);print(l.bound(),l.runtime_byte())"


def run(args, cwd, *, check=True, env=None):
    return subprocess.run(args, cwd=cwd, check=check, capture_output=True, env=env)


def sections(b):
    offset = struct.unpack_from("<Q", b, 40)[0]
    step, count, names = struct.unpack_from("<HHH", b, 58)
    rows = [struct.unpack_from("<II4QII2Q", b, offset + i * step) for i in range(count)]
    def name(i):
        start = rows[names][4] + i
        return b[start:b.index(0, start)].decode()
    return rows, {name(s[0]): s for s in rows}


def facts(b):
    ss, ns = sections(b)
    assert ".gnu.version_d" not in ns and ".gnu.version_r" not in ns
    d = ns[".dynamic"]
    pool = ns[".dynstr"]
    assert ss[d[6]] == pool and pool[2] & 2
    rows = list(struct.iter_unpack("<QQ", b[d[4]:d[4]+d[5]]))
    [index] = [v for t, v in rows if t == 29]
    assert all(t != 15 for t, _ in rows)
    offset, va = pool[4] + index, pool[3] + index
    end = b.index(0, offset)
    indices = [v for t, v in rows if t in (1, 14, 15, 29)]
    found = []
    for name in (".dynsym", ".symtab"):
        s = ns[name]
        strings = ss[s[6]]
        for i in range(s[4], s[4] + s[5], s[9]):
            k, info, _, owner, value, size = struct.unpack_from("<IBBHQQ", b, i)
            if name == ".dynsym":
                assert strings == pool
                indices.append(k)
            if b.startswith(b"offline\0", strings[4]+k):
                assert name == ".symtab" and info == 1 and size == 1
                assert 0 < owner < len(ss)
                section = ss[owner]
                pos = section[4] + value - section[3]
                filebyte = b[pos] if section[4] <= pos < section[4]+section[5] else None
                found.append((section == pool, value, filebyte))
    [symbol] = found
    assert sum(b.index(0, pool[4] + k) == end for k in indices) == 1
    return offset, va, b[offset:end], symbol


def providers(w):
    for name, ret in [("original-long-provider", 17), ("new", 29)]:
        p = w / name
        p.mkdir()
        (p / "provider.c").write_text(f"int answer(void){{return {ret};}}\n")
        run(["cc", "-shared", "-nostdlib", "-fPIC", "-Wl,--build-id=none,-soname,libfit.so",
             "provider.c", "-o", "libfit.so"], p)
    (w / "main.c").write_text("extern int answer(void); int bound(void){return answer();}\n")


def build(w, name, position, allocated, reads):
    # GNU ld appends this empty input .dynstr after its synthesized strings.
    section = ('.section .dynstr,"a"\n.local offline\n.type offline,%object\n'
               f'.set offline,.+({position})\n' if allocated else
               '.section .debug_fit,"",%progbits\n'
               f'.space {position}\n.local offline\n.type offline,%object\noffline: .byte 74\n')
    body = ("adrp x0,offline\n add x0,x0,:lo12:offline\n ldrb w0,[x0]"
            if reads else "mov w0,#74\n nop\n nop")
    (w / "watch.S").write_text(section + '.size offline,1\n.text\n.p2align 2\n.global runtime_byte\n'
                              '.type runtime_byte,%function\nruntime_byte:\n ' + body +
                              '\n ret\n.size runtime_byte,.-runtime_byte\n.section .note.GNU-stack,"",%progbits\n')
    run(["cc", "-fPIC", "-c", "watch.S", "-o", "watch.o"], w)
    run(["cc", "-nostdlib", "-shared", "-fPIC", "-Wl,--build-id=none,--enable-new-dtags,-rpath,"+OLD,
         "main.c", "watch.o", "-Loriginal-long-provider", "-lfit", "-o", name], w)


def guest(path):
    q = run([sys.executable, "-B", "-c", RUN, path], path.parent, check=False)
    return tuple(map(int, q.stdout.split())) if q.returncode == 0 else None


def exercise(w, tools, env):
    providers(w)
    originals = {}
    for label, delta, alloc, live in [
            ("unused",8,False,False), ("live",8,False,True), ("allocated",8,True,True),
            ("equal",0,False,True), ("exclusive",len(OLD)+1,False,True)]:
        src = w / (label+".so")
        build(w, src, 0, False, live)
        _, va, _, _ = facts(src.read_bytes())
        if alloc:
            _, ns = sections(src.read_bytes())
            start = ns[".dynstr"][3] + ns[".dynstr"][5]
            position = va + delta - start
        else:
            position = va + delta
        build(w, src, position, alloc, live)
        orig = src.read_bytes()
        originals[label] = orig
        off, addr, old, (isalloc, symva, filebyte) = facts(orig)
        assert old == OLD.encode() and addr == va and isalloc == alloc and symva == va+delta
        assert filebyte == (orig[off+delta] if alloc else 74)
        q = guest(src)
        before = orig[off+delta] if live else 74
        assert q == (17, before)
        target = w / "direct.so"
        run(["lean", "--run", HERE/"Direct.lean", src, NEW, target], w, env=env)
        direct = target.read_bytes()
        assert direct == (orig[:off] + NEW.encode() + b"\0" +
                          b"X"*(len(OLD)-len(NEW)-1) + orig[off+len(OLD):])
        after = direct[off+delta] if live else 74
        assert guest(target) == (29, after)
        for mode, tool in tools.items():
            protects = (mode == "selected" or (mode == "filtered" and alloc)) and delta == 8
            for flagged in [False, True]:
                results = []
                for printed in [False, True]:
                    out = w / "out.so"
                    out.write_bytes(b"sentinel")
                    flags = (["--no-clobber-old-sections"] if flagged else []) + (["--print-rpath"] if printed else [])
                    result = run([tool, *flags, "--set-rpath", NEW, "--output", out, src], w, check=False)
                    data = out.read_bytes()
                    assert result.stdout == ((OLD+"\n").encode() if printed else b"")
                    if protects and flagged:
                        assert result.returncode == 1 and b"retained reader" in result.stderr and data == b"sentinel"
                        outcome = "refused; destination intact"
                    else:
                        assert result.returncode == 0 and not result.stderr
                        assert (data == direct) == (not protects)
                        current = facts(data)
                        assert current[2] == NEW.encode()
                        assert current[3][2] == (None if alloc and protects else data[off+delta] if alloc else 74)
                        assert guest(out) == (29, before if protects else after)
                        assert run([tool, "--print-rpath", out], w).stdout == (NEW+"\n").encode()
                        selected_lib, hidden = w/"new/libfit.so", w/"new/hidden.so"
                        selected_lib.rename(hidden)
                        assert guest(out) is None
                        hidden.rename(selected_lib)
                        outcome = f"{'relocated' if protects else 'direct'}, guest {guest(out)}, section byte {current[3][2]}"
                    inplace = w / "inplace.so"
                    inplace.write_bytes(orig)
                    os.utime(inplace, ns=(1_000_000_000,1_000_000_000))
                    same = run([tool, *flags, "--set-rpath", NEW, inplace],w,check=False)
                    assert (same.returncode,same.stdout,same.stderr) == (result.returncode,result.stdout,result.stderr)
                    assert inplace.read_bytes() == (orig if result.returncode else data)
                    assert (inplace.stat().st_mtime_ns == 1_000_000_000) == bool(result.returncode)
                    results.append(data)
                assert results[0] == results[1]
                print(f"{label:10} {mode:8} flagged={int(flagged)} {outcome}")
        assert src.read_bytes() == orig
    a, b = originals["unused"], originals["live"]
    _, ns = sections(a)
    start, length = ns[".text"][4:6]
    changes = [i for i,(x,y) in enumerate(zip(a,b,strict=True)) if x != y]
    assert len(changes) == 12 and all(start <= i < start+length for i in changes)
    print("12 distinguishing instruction bytes at file offsets", changes)


def exported(w, tools):
    source = w / "watch.S"
    source.write_text('.section .dynstr,"a"\n.global offline\n.type offline,%object\n'
                      '.set offline,.-23\n.size offline,1\n'
                      '.section .debug_fit,"",%progbits\n.space 2000,74\n'
                      '.section .note.GNU-stack,"",%progbits\n')
    run(["cc","-fPIC","-c","watch.S","-o","watch.o"], w)
    # Preserve the same exported-name roster as the local-function controls.
    (w/"main.c").write_text("extern int answer(void); int bound(void){return answer();} int runtime_byte(void){return 74;}\n")
    base = w/"export.so"
    run(["cc","-nostdlib","-shared","-fPIC","-Wl,--build-id=none,--enable-new-dtags,-rpath,"+OLD,
         "main.c","watch.o","-Loriginal-long-provider","-lfit","-o",base],w)
    raw = base.read_bytes()
    rows, ns = sections(raw)
    pool = ns[".dynstr"]
    off = raw.index(OLD.encode()+b"\0", pool[4], pool[4]+pool[5])
    va = pool[3]+off-pool[4]+8
    debug = ns[".debug_fit"]
    assert debug[2] & 2 == 0 and debug[3] == 0 and raw[debug[4]+va] == 74
    altered = bytearray(raw)
    for label in [".symtab",".dynsym"]:
        table = ns[label]
        strings = rows[table[6]]
        matches = []
        for i in range(table[4],table[4]+table[5],table[9]):
            k, info, _, owner, value, size = struct.unpack_from("<IBBHQQ",raw,i)
            if raw.startswith(b"offline\0",strings[4]+k):
                assert info == 17 and rows[owner] == pool and value == va and size == 1
                matches.append(i)
        [i] = matches
        struct.pack_into("<H",altered,i+6,rows.index(debug))
    mutant = w/"export-debug.so"
    mutant.write_bytes(altered)
    assert sum(a != b for a,b in zip(raw,altered,strict=True)) == 2
    def lookup(path):
        cmd = 'import ctypes,sys;l=ctypes.CDLL(sys.argv[1]);print(l.bound(),ctypes.c_ubyte.in_dll(l,"offline").value)'
        return tuple(map(int,run([sys.executable,"-B","-c",cmd,path],w).stdout.split()))
    for src in [base,mutant]:
        assert lookup(src) == (17,111)
        for mode,tool in tools.items():
            out = w/"export-out.so"
            for flagged in [False,True]:
                out.write_bytes(b"sentinel")
                flags = ["--no-clobber-old-sections"] if flagged else []
                res = run([tool,*flags,"--set-rpath",NEW,"--output",out,src],w,check=False)
                if flagged and mode != "reference":
                    assert res.returncode == 1 and b"retained reader" in res.stderr and out.read_bytes()==b"sentinel"
                else:
                    assert res.returncode == 0 and lookup(out)==(29,110 if mode=="reference" else 111)
            print(f"{src.name:16} {mode:8} dlsym byte {110 if mode=='reference' else 111}; flagged "
                  + ("published" if mode=="reference" else "refused"))


if __name__ == "__main__":
    ref, selected, filtered, facets = map(Path, sys.argv[1:])
    tools = dict(reference=ref.resolve(), selected=selected.resolve(), filtered=filtered.resolve())
    for name, tool in tools.items():
        print(name, hashlib.sha256(tool.read_bytes()).hexdigest())
    with tempfile.TemporaryDirectory(prefix="patchelf-private-runpath-") as tmp:
        exercise(Path(tmp), tools, dict(os.environ, LEAN_PATH=str(facets.resolve())))
        exported(Path(tmp), tools)
