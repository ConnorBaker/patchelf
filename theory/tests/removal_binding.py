"""Check the selected editor's dependency erasure against a symbol's ELF binding."""
import os
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from named_dependency import directory, dynamic, names_for_tag, needed_names, string
from needed_version import NEW, OLD, VERSIONED_BINDING, provider
from needed_wire import ENV, run, tags

NEEDED, SYMINFO, SYMINSZ, SYMINENT = 1, 0x6ffffeff, 0x6ffffdfe, 0x6ffffdff
SHT_SYMINFO, NONE, POSFLAG = 0x6ffffffc, 0xfffd, 0x6ffffdfd
GUEST = VERSIONED_BINDING + """
if len(sys.argv) > 4:
    dynamic = (c.c_void_p * 3).from_address(link.value)[2]
    tail = (c.c_uint64 * 2).from_address(dynamic + int(sys.argv[4]))
    assert tuple(tail) == (1, int(sys.argv[5]))
assert library.call() == 31 and slot.value == answer
"""


def answer_ordinal(raw, syms, strs, count):
    found, = (i for i in range(count)
              if string(raw, strs + struct.unpack_from("<I", raw, syms + 24*i)[0]) == b"answer")
    return found


def fixture(root, bound, runtime, second_flag=None, version="PACKAGE_1", build_id=False, runpath="$ORIGIN", strip=True):
    provider(root, NEW, 79, "OTHER")
    provider(root, OLD, 31, version)
    src = root / "requester.so"
    run("cc", *(["-s"] if strip else []), "-nostdlib", "-shared", "-fPIC", "-Wl,--no-as-needed,-rpath," + runpath,
        *(["-Wl,--build-id=sha1"] if build_id else []),
        *(["-Wl,--spare-dynamic-tags=8"] if second_flag is not None else []),
        "-x", "c", "-", "-L" + str(root), "-lold", "-lnew", "-o", src, input=b"""
        extern int answer(void);
        int call(void) { return answer(); }
        __asm__(".pushsection .binding_info,\\"a\\"\\n.balign 4\\n.space 64\\n.popsection");
        """)
    raw = bytearray(src.read_bytes())
    _, ss, shoff, stride, labels = directory(raw)
    marker, = (i for i, s in enumerate(ss) if string(raw, labels + s[0]) == b".binding_info")
    syms, = (i for i, s in enumerate(ss) if s[1] == 11)
    dt, = (i for i, s in enumerate(ss) if s[1] == 6)
    assert all(s[1] != 2 for s in ss) == strip
    symbols, tab, storage = ss[syms], ss[dt], ss[marker]
    table = dynamic(raw, tab[4], tab[5])
    assert [t for t, _ in table[:3]] == [NEEDED, NEEDED, 29]
    old, new, path = table[:3]
    if second_flag is None:
        table[:3] = [new, path, old]
    else:
        table[:3] = [(POSFLAG, 4), new, (POSFLAG, 1), old, (POSFLAG, second_flag), old, path]
    count = symbols[5] // symbols[9]
    assert 4*count <= storage[5]
    answer = answer_ordinal(raw, symbols[4], ss[symbols[6]][4], count)
    info = struct.pack("<HH", 1, 0) + struct.pack("<HH", NONE, 0) * (count - 1)
    raw[storage[4]:storage[4] + len(info)] = info
    struct.pack_into("<HH", raw, storage[4] + 4*answer, bound, int(bound != NONE))
    if runtime:
        table += [(SYMINFO, storage[3]), (SYMINSZ, 4*count), (SYMINENT, 4)]
    else:
        label = labels + storage[0]
        raw[label:label + len(b".binding_info")] = b".SUNW_syminfo"
        base = shoff + marker*stride
        struct.pack_into("<I", raw, base + 4, SHT_SYMINFO)
        struct.pack_into("<QIIQQ", raw, base + 32, 4*count, syms, dt, 4, 4)
    assert (len(table) + 1)*16 <= tab[5]
    for i, row in enumerate(table + [(0, 0)]):
        struct.pack_into("<QQ", raw, tab[4] + 16*i, *row)
    src.write_bytes(raw)
    return src


def binding(file, runtime):
    raw = file.read_bytes()
    ph, ss, *_ = directory(raw)
    def mapped(va, size):
        p, = (p for p in ph if p[0] == 1 and p[3] <= va and va+size <= p[3]+p[5])
        return p[2] + va-p[3]
    if runtime:
        assert all(s[1] != SHT_SYMINFO for s in ss)
        p, = (p for p in ph if p[0] == 2)
        rows = dynamic(raw, mapped(p[3], p[5]), p[5])
        d = dict(rows)
        base, extent = mapped(d[SYMINFO], d[SYMINSZ]), d[SYMINSZ]
        assert d[SYMINENT] == 4 and d[11] == 24
        syms, strs = mapped(d[6], 24*(extent//4)), mapped(d[5], d[10])
    else:
        info, = (s for s in ss if s[1] == SHT_SYMINFO)
        tab, sym = ss[info[7]], ss[info[6]]
        assert tab[1] == 6 and sym[1] in (2, 11) and info[9] == 4 and sym[9] == 24
        rows = dynamic(raw, tab[4], tab[5])
        base, extent, syms, strs = info[4], info[5], sym[4], ss[sym[6]][4]
    i = answer_ordinal(raw, syms, strs, extent // 4)
    ordinal, flags = struct.unpack_from("<HH", raw, base + 4*i)
    def modifier(i):
        return rows[i-1][1] if i and rows[i-1][0] == POSFLAG else None
    modifiers = [modifier(i) for i, (tag, _) in enumerate(rows) if tag == NEEDED]
    if ordinal >= 0xff00:
        return (ordinal, flags), modifiers
    if not runtime:  # A section-bound symbol can reference an entry after DT_NULL.
        rows = list(struct.iter_unpack("<QQ", raw[tab[4]:tab[4]+tab[5]]))
    tag, index = rows[ordinal]
    assert tag == NEEDED, (ordinal, tag)
    return (string(raw, strs + index), flags, modifier(ordinal)), modifiers


def split_symbol_pool(root):
    src = fixture(root, 2, False, runpath="$ORIGIN:.........", strip=False)
    raw = bytearray(src.read_bytes())
    _, sections, sh, stride, _ = directory(raw)
    si, = (i for i, s in enumerate(sections) if s[1] == SHT_SYMINFO)
    sym, dt = (sections[i] for i in sections[si][6:8])
    pool = sections[sym[6]]
    rows = dynamic(raw, dt[4], dt[5])
    new, path, old = rows[:3]
    assert (new[0], path[0], old[0]) == (NEEDED, 29, NEEDED)
    spare = path[1] + len(b"$ORIGIN")
    assert string(raw, pool[4] + spare) == b":........."
    raw[pool[4]+spare:pool[4]+spare+10] = b"\0libold.so"
    for i, row in enumerate((path, old, new)):
        struct.pack_into("<QQ", raw, dt[4]+16*i, *row)

    # Both offsets spell libold.so in the ordinary pool. Only the second one gives
    # the original shadow.so to the symbol that reads the same DYNAMIC operand.
    private = raw[pool[4]:pool[4]+pool[5]]
    for pos, name in ((old[1], b"absent.so"), (new[1], b"shadow.so"), (spare+1, b"shadow.so")):
        private[pos:pos+len(name)] = name
    (i, target), = ((i, s) for i, s in enumerate(sections) if s[1] == 2)
    strings = sections[target[6]]
    assert target[5] >= sym[5] and strings[5] >= len(private)
    raw[strings[4]:strings[4]+len(private)] = private
    raw[target[4]:target[4]+sym[5]] = raw[sym[4]:sym[4]+sym[5]]
    struct.pack_into("<QII", raw, sh+i*stride+32, sym[5], target[6], sym[7])
    struct.pack_into("<I", raw, sh+si*stride+40, i)
    src.write_bytes(raw)
    return src


def observable_tail(src):
    raw = bytearray(src.read_bytes())
    ph, sections, table, stride, _ = directory(raw)
    index, section = next((i, s) for i, s in enumerate(sections) if s[1] == 6)
    segment, = (p for p in ph if p[0] == 2)
    assert (section[4], section[5]) == (segment[2], segment[5])
    rows = dynamic(raw, section[4], section[5])
    stop = 16 * (len(rows) + 1)
    assert stop + 16 <= section[5]
    strings = sections[section[6]][4]
    operand, = (v for tag, v in rows if tag == NEEDED and string(raw, strings + v) == NEW.encode())
    # The section ends with DT_NULL. The larger segment retains a separately observed pair.
    struct.pack_into("<Q", raw, table + index * stride + 32, stop)
    struct.pack_into("<QQ", raw, section[4] + stop, NEEDED, operand)
    src.write_bytes(raw)
    return [str(stop), str(operand)]


def unmarked_add(command, root, source, required, version="PACKAGE_1"):
    before = tags(source)[0]
    expected = binding(source, False)[0]
    for added in (OLD, NEW):
        target = root / "added"
        target.write_bytes(b"prior destination")
        result = subprocess.run([command, "--print-needed", "--add-needed", added, "--output",
                                 target, source], env=ENV, capture_output=True)
        assert result.stdout.splitlines() == before
        if result.returncode:
            assert added not in required and target.read_bytes() == b"prior destination"
            continue
        assert all(names == [added.encode(), *before] for names in needed_names(target))
        quiet = root / "quiet-added"
        assert not run(command, "--add-needed", added, "--output", quiet, source).stdout
        assert quiet.read_bytes() == target.read_bytes()
        assert binding(target, False)[0] == expected
        slot, = (line.split()[0] for line in run("readelf", "-rW", target).stdout.splitlines()
                 if b"JUMP_SLOT" in line and ("answer@" + version).encode() in line)
        for mode in (os.RTLD_LAZY, os.RTLD_NOW):
            run(sys.executable, "-c", GUEST.replace("PACKAGE_1", version), target, str(mode), slot)


def check(command, root, bound, runtime, watch_tail=False, second_flag=None, split=False):
    src = split_symbol_pool(root) if split else fixture(root, bound, runtime, second_flag)
    if not split and not runtime and second_flag is None:
        unmarked_add(command, root, src, [OLD, NEW] if bound == NONE else [])
    watch = observable_tail(src) if watch_tail else []
    if watch:
        copy = root / "copy"
        run(command, "--remove-needed", "absent.so", "--output", copy, src)
        assert copy.read_bytes() == src.read_bytes()
    expected = (NONE, 0) if bound == NONE else (OLD.encode(), 1, 1 if second_flag is not None else None)
    survivors = [OLD.encode()] * (2 if second_flag is not None else 1)
    before = [NEW.encode(), *survivors]
    if split:
        expected, before = (b"shadow.so", 1, None), [OLD.encode(), NEW.encode()]
    removed, added = root / "removed", root / "added"
    cases = [(None, src, [], before, b"$ORIGIN"),
             (src, removed, ["--remove-needed", NEW], survivors, b"$ORIGIN"),
             (removed, root / "pathless", ["--remove-rpath"], survivors, b"")]
    if split:
        after = [OLD.encode(), *before]
        cases += [(src, added, ["--add-needed", OLD], after, b"$ORIGIN"),
                  (added, root / "added-pathless", ["--remove-rpath"], after, b"")]
    for previous, file, operation, needed, path in cases:
        if previous:
            edit = run(command, "--print-needed", *operation, "--output", file, previous)
            assert edit.stdout.splitlines() == needed_names(previous)[0]
        if previous and (watch or second_flag is not None):
            quiet = root / "quiet"
            assert not run(command, *operation, "--output", quiet, previous).stdout
            assert quiet.read_bytes() == file.read_bytes()
        assert tags(file)[0] == needed and needed_names(file) == (needed,) * 3
        assert names_for_tag(file, 15) == ([],) * 3
        assert names_for_tag(file, 29) == (([path] if path else []),) * 3
        actual, modifiers = binding(file, runtime)
        assert actual == expected, (file, actual, expected)
        if second_flag is not None:
            assert modifiers == ([4] if file == src else []) + [1, second_flag]
        assert run(command, "--print-rpath", file).stdout == path + b"\n"
        rel, = (r.split()[0] for r in run("readelf", "-rW", file).stdout.splitlines()
                if b"JUMP_SLOT" in r and b"answer@PACKAGE_1" in r)
        for mode in (os.RTLD_LAZY, os.RTLD_NOW):
            guest = [sys.executable, "-c", GUEST, file, str(mode), rel, *watch]
            subprocess.run(guest, env=ENV | {"LD_LIBRARY_PATH": str(root)}, check=True)
            if path:
                run(*guest)  # $ORIGIN suffices without the explicit provider directory.
            else:
                missing = subprocess.run(guest, env=ENV, capture_output=True)
                assert missing.returncode and b"libold.so: cannot open" in missing.stderr
        if (watch or second_flag is not None) and file == src:
            (root / NEW).rename(root / "withdrawn-provider")
            for mode in (os.RTLD_LAZY, os.RTLD_NOW):
                original = subprocess.run([sys.executable, "-c", GUEST, src, str(mode), rel, *watch],
                                          env=ENV, capture_output=True)
                assert original.returncode and b"libnew.so: cannot open" in original.stderr


def auxiliary_order(commands, root):
    src = split_symbol_pool(root)
    original = bytearray(src.read_bytes())
    _, ss, sh, stride, labels = directory(original)
    info, = (s for s in ss if s[1] == SHT_SYMINFO)
    dt, sym = ss[info[7]], ss[info[6]]
    pool, private = ss[dt[6]], ss[sym[6]]
    rows = dynamic(original, dt[4], dt[5])
    spellings = original[pool[4]:pool[4]+pool[5]]
    aux = (0x7ffffffd, spellings.index(b"PACKAGE_1\0"))  # DT_AUXILIARY
    old, = (i for t, i in rows if t == NEEDED and string(spellings, i) == OLD.encode())
    assert string(original, private[4]+old) == b"absent.so"
    original[private[4]+old:private[4]+old+9] = b"shadow.so"
    spare, = (i for i, s in enumerate(ss) if string(original, labels+s[0]) == b".comment")
    alternate = root / "alternate"
    alternate.mkdir()
    provider(alternate, OLD, 93, "OTHER")
    (alternate / OLD).rename(alternate / "PACKAGE_1")
    guest = VERSIONED_BINDING + '''
assert library.call() == 31 and slot.value == answer
assert bool(ld.dlopen(b"PACKAGE_1", os.RTLD_NOLOAD | os.RTLD_LAZY)) == (sys.argv[4] == "present")
'''
    for width in (aux[1], len(spellings)):
        raw = original.copy()
        # The printer needs only NEEDED from its named table. The loader can read the auxiliary in both cases.
        struct.pack_into("<I", raw, sh+stride*dt[6], 0)
        struct.pack_into("<IIQQQQIIQQ", raw, sh+stride*spare, pool[0], 3, 0, 0, len(raw), width, 0, 0, 1, 0)
        raw += spellings[:width]
        for front in (False, True):
            offered = rows + [aux]
            if front:
                # A bound dependency constrains ordinal 2 while the loader visits NEEDED and AUXILIARY in order.
                offered[3], offered[-1] = offered[-1], offered[3]
            assert (len(offered)+1)*16 <= dt[5]
            for j, row in enumerate(offered + [(0, 0)]):
                struct.pack_into("<QQ", raw, dt[4]+16*j, *row)
            src.write_bytes(raw)
            files = [src]
            for j, command in enumerate(commands):
                out = root / f"removed-{j}"
                p = run(command, "--print-needed", "--remove-needed", NEW, "--output", out, src)
                assert p.stdout.splitlines() == [OLD.encode(), NEW.encode()]
                files.append(out)
                if j == 0 and width == len(spellings):
                    pathless = root / "pathless"
                    assert run(command, "--print-rpath", "--remove-rpath", "--output", pathless, out).stdout == b"$ORIGIN\n"
                    assert all(names_for_tag(pathless, tag) == ([],) * 3 for tag in (15, 29))
                    files.append(pathless)
            for file in files:
                expected = [OLD.encode(), NEW.encode()] if file == src else [OLD.encode()]
                assert needed_names(file) == (expected,) * 3
                slot, = (l.split()[0] for l in run("readelf", "-rW", file).stdout.splitlines()
                         if b"JUMP_SLOT" in l and b"answer@PACKAGE_1" in l)
                for present in (False, True):
                    search = f"{alternate}{os.pathsep}{root}" if present else str(root)
                    env = ENV | {"LD_LIBRARY_PATH": search}
                    for mode in (os.RTLD_LAZY, os.RTLD_NOW):
                        subprocess.run([sys.executable, "-c", guest, file, str(mode), slot,
                                        "present" if present else "absent"], env=env, check=True)
                assert binding(file, False)[0] == (b"shadow.so", 1, None)


def packed_path(commands, root):
    provider(root, OLD, 31, "PACKAGE_1")
    main = root / "app.c"
    main.write_text("extern int answer(void); static int value = 7; static int *volatile p = &value;\n"
                    "int main(void) { return *p == 7 ? answer() : 1; }\n")
    cc = ["cc", "-fPIE", "-pie", "-Wl,-rpath,$ORIGIN", main, "-L" + str(root), "-lold"]
    packed, plain = root / "packed", root / "plain"
    for linker in ([], ["-fuse-ld=lld"]):
        built = subprocess.run([*cc, *linker, "-Wl,-z,pack-relative-relocs", "-o", packed],
                               env=ENV, capture_output=True)
        if built.returncode == 0 and b"(RELR)" in run("readelf", "-dW", packed).stdout:
            break
    else:
        print("skipping DT_RELR: no supporting linker", file=sys.stderr)
        linker = []
        packed = None
    run(*cc, *linker, "-Wl,-z,nopack-relative-relocs", "-o", plain)
    for src in ([plain, packed] if packed else [plain]):
        address, = (row.split()[0] for row in run("nm", "-an", src).stdout.splitlines() if row.endswith(b" p"))
        rows = run("readelf", "-rW", src).stdout.splitlines()
        raw = src.read_bytes()
        table, = (s for s in directory(raw)[1] if s[1] == 6)
        tags = dict(dynamic(raw, table[4], table[5]))
        if src == packed:
            assert tags[35] > 0 and tags[36] and tags[37] == 8 and [address] in [r.split() for r in rows]
        else:
            assert 36 not in tags and any(r.startswith(address) and b"RELATIVE" in r for r in rows)
        assert subprocess.run([src], env=ENV).returncode == 31
        for command in commands:
            out = root / "withdrawn"
            run(command, "--remove-rpath", "--output", out, src)
            assert run(command, "--print-rpath", out).stdout == b"\n"
            assert OLD.encode() in run(command, "--print-needed", out).stdout.splitlines()
            failed = subprocess.run([out], env=ENV, capture_output=True)
            assert failed.returncode and b"libold.so: cannot open" in failed.stderr
            assert subprocess.run([out], env=ENV | {"LD_LIBRARY_PATH": str(root)}).returncode == 31


def cached_add(command, root, path_editors=()):
    source = fixture(root, 0, False, version="N", build_id=True)
    raw = bytearray(source.read_bytes())
    programs, sections, *_, labels = directory(raw)
    def section(name):
        return next(s for s in sections if string(raw, labels+s[0]) == name)
    dyn = section(b".dynamic")[4]
    raw[dyn:dyn+16], raw[dyn+32:dyn+48] = raw[dyn+32:dyn+48], raw[dyn:dyn+16]
    source.write_bytes(raw)
    unmarked_add(command, root, source, [OLD], "N")
    built = root / "marked.so"
    run(command, "--build-resolution-cache", "--output", built, source)
    raw = bytearray(built.read_bytes())
    programs, sections, *_, labels = directory(raw)
    cache = section(b".note.nixos.ldcache")
    build_note = section(b".note.gnu.build-id")
    need = section(b".gnu.version_r")[4]
    head = build_note[4]+16
    stop = cache[4]+cache[5]
    assert raw[stop-4:stop] == b"N\0\0\0" and head+16 <= build_note[4]+build_note[5]
    d = section(b".dynamic")
    row, = (i for i, (k, _) in enumerate(dynamic(raw, d[4], d[5])) if k == 0x6ffffffe)
    load, = (p for p in programs if p[0] == 1 and p[2] == 0)
    assert load[3] == 0 and load[5] == load[6] == stop
    ph = struct.unpack_from("<Q", raw, 32)[0] + programs.index(load)*struct.unpack_from("<H", raw, 54)[0]
    aux = need+struct.unpack_from("<I", raw, need+8)[0]
    raw[head:head+16] = raw[need:need+16]
    struct.pack_into("<Q", raw, d[4]+16*row+8, head)
    slot, = (l.split()[0] for l in run("readelf", "-rW", built).stdout.splitlines() if b"JUMP_SLOT" in l and b"answer@N" in l)
    guest = GUEST.replace("PACKAGE_1", "N")
    def observe(file, marked, names, local=False, preload=False):
        b = file.read_bytes()
        _, ss, *_, labels = directory(b)
        assert any(string(b, labels+s[0]) == b".note.nixos.ldcache" for s in ss) == marked
        assert tags(file)[0] == names and binding(file, False)[0] == (b"libold.so", 1, None)
        environment = ("env",) + (("LD_LIBRARY_PATH=" + str(root),) if local else ())
        live = run(*environment, sys.executable, "-B", str(Path(__file__).with_name("cache_build_id.py")), "--live", file).stdout.split()
        assert live[0] == b"31" and (live[2] != b"-") == marked
        if preload:
            environment += ("LD_PRELOAD=" + str(root / NEW),)
        for mode in (os.RTLD_LAZY, os.RTLD_NOW):
            run(*environment, sys.executable, "-c", guest, file, str(mode), slot)
        return live[1]  # Original mapped GNU build ID.
    for tool in path_editors:
        # The original has a SONAME and no path. Only the loader's version array
        # occupies the cache payload; readelf still sees the named .gnu.version.
        original = bytearray(built.read_bytes())
        versions = section(b".gnu.version")
        at = cache[4] + 24
        assert at + versions[5] <= stop
        original[at:at+versions[5]] = original[versions[4]:versions[4]+versions[5]]
        for i, (tag, _) in enumerate(dynamic(original, d[4], d[5])):
            row_pos = d[4] + 16*i
            if tag == 29:  # Reuse the $ORIGIN spelling as DT_SONAME.
                struct.pack_into("<Q", original, row_pos, 14)
            if tag == 0x6ffffff0:  # DT_VERSYM addresses the copy inside the cache.
                struct.pack_into("<Q", original, row_pos+8, cache[3]+24)
        source.write_bytes(original)
        needs = [OLD.encode(), NEW.encode()]
        # Global libnew.so exports answer@@OTHER (79); the request for answer@N
        # must still bind libold.so (31), before or after the call as appropriate.
        build_id = observe(source, True, needs, local=True, preload=True)
        renamed, repeated = root / "renamed.so", root / "repeated.so"
        edit = run(tool, "--print-soname", "--set-soname", "IGIN", "--remove-rpath",
                   "--output", renamed, source)
        assert edit.stdout == b"$ORIGIN\n"
        assert run(tool, "--print-soname", renamed).stdout == b"IGIN\n"
        run(tool, "--set-rpath", "", "--output", repeated, renamed)
        for file in (renamed, repeated):
            assert observe(file, False, needs, local=True, preload=True) == build_id
    for at in (stop-4, stop):
        # One DT_VERNEED auxiliary hash uses the cache's last 'N'. Its neighbor
        # starts just outside that cache. The named GNU version section stays intact.
        data = bytearray(raw)
        data[at:at+16] = raw[aux:aux+16]
        struct.pack_into("<I", data, head+8, at-head)
        struct.pack_into("<QQ", data, ph+32, at+16, at+16)
        source.write_bytes(data)
        needs = [OLD.encode(), NEW.encode()]
        build_id = observe(source, True, needs)
        changed_path = root / "changed-path.so"
        run(command, "--set-rpath", "", "--output", changed_path, source)
        assert struct.unpack_from("<I", changed_path.read_bytes(), at) == (78,)
        assert observe(changed_path, False, needs, local=True) == build_id
        pathless = bytearray(data)
        searched = [r for r in dynamic(data, d[4], d[5]) if r[0] not in (15, 29)]
        for i, row_value in enumerate([*searched, (0, 0)]):
            struct.pack_into("<QQ", pathless, d[4]+16*i, *row_value)
        stripped, cleared, repeated = (root / n for n in ("pathless.so", "cleared.so", "repeated.so"))
        stripped.write_bytes(pathless)
        assert observe(stripped, True, needs, local=True) == build_id
        if at == stop-4:
            # The first LOAD and the last cache section header share eight bytes.
            # Retiring that section must keep the program's original mapped readers.
            shared = bytearray(pathless)
            programs, sections, sh, stride, _ = directory(shared)
            last = sh + len(sections)*stride
            assert programs[0][0] == 1 and sections[-1] == cache and last == len(shared)
            phoff, = struct.unpack_from("<Q", shared, 32)
            width, count = struct.unpack_from("<HH", shared, 54)
            shared[last-8:] = shared[phoff:phoff+width*count]
            struct.pack_into("<Q", shared, 32, last-8)
            overlap = root / "overlapping-load.so"
            overlap.write_bytes(shared)
            assert observe(overlap, True, needs, local=True) == build_id
            run(command, "--remove-rpath", "--output", cleared, overlap)
            assert observe(cleared, False, needs, local=True) == build_id
            run(command, "--set-rpath", "", "--output", repeated, cleared)
            assert repeated.read_bytes() == cleared.read_bytes()
        for tool in (command, *path_editors):
            for edit in (("--remove-rpath",), ("--set-rpath", ""), ("--force-rpath", "--set-rpath", "")):
                run(tool, *edit, "--output", cleared, stripped)
                assert struct.unpack_from("<I", cleared.read_bytes(), at) == (78,)
                assert observe(cleared, False, needs, local=True) == build_id
                run(tool, "--set-rpath", "", "--output", repeated, cleared)
                assert repeated.read_bytes() == cleared.read_bytes()
        previous = None
        for printed in (False, True):
            output = root / "added.so"
            result = run(command, *(["--print-needed"] if printed else []), "--add-needed", OLD, "--output", output, source)
            assert result.stdout == (b"libold.so\nlibnew.so\n" if printed else b"")
            assert observe(output, False, [OLD.encode(), *needs]) == build_id
            current = output.read_bytes()
            assert previous is None or current == previous
            previous = current
        run(command, "--build-resolution-cache", "--output", built, output)
        assert observe(built, True, [OLD.encode(), *needs]) == build_id


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        packed_path([Path(p).resolve() for p in sys.argv[1:]], Path(tmp))
    with TemporaryDirectory() as tmp:
        auxiliary_order([Path(p).resolve() for p in sys.argv[1:]], Path(tmp))
    with TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp), 2, False, split=True)
    with TemporaryDirectory() as tmp:
        cached_add(Path(sys.argv[1]).resolve(), Path(tmp), [Path(p).resolve() for p in sys.argv[2:]])
    for bound, runtime in ((2, False), (NONE, False), (2, True)):
        with TemporaryDirectory() as tmp:
            check(Path(sys.argv[1]).resolve(), Path(tmp), bound, runtime)
    with TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp), 2, True, watch_tail=True)
    # For answer bound to ordinal 3, the first of two identical names has POSFLAG 1.
    for bound, runtime, second in ((3, False, 2), (3, True, 2), (3, False, 1), (NONE, False, 2)):
        with TemporaryDirectory() as tmp:
            check(Path(sys.argv[1]).resolve(), Path(tmp), bound, runtime, second_flag=second)
