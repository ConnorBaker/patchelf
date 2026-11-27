"""A resolved ELF symbol observes one byte of DT_RUNPATH while a package switches providers."""
import argparse
from contextlib import chdir
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "theory/tests"))
from soname import COMMAND, ENV, READERS, run, sections
from needed_version import upstream


def package(root, enrolled=False):
    for name, value in [("A", 31), ("B", 79)]:
        directory = root / name
        directory.mkdir()
        run("cc", "-nostdlib", "-shared", "-fPIC", "-Wl,-soname,libchoice.so", "-x", "c",
            "-", "-o", directory / "libchoice.so", input=f"int value(void){{return {value};}}".encode())
    src = root / "package.so"
    run("cc", "-nostdlib", "-shared", "-fPIC", "-fuse-ld=bfd", "-Wl,--build-id=none,-rpath,A",
        "-x", "c", "-", "-L" + str(root / "A"), "-lchoice", "-o", src, input=b"""
volatile unsigned char witness = 1;
int A(void) { return 51; } int B(void) { return 73; }
int observed(void) { return witness; }
extern int value(void); int call(void) { return value(); }
""" + (b"unsigned char encoded=7;" if enrolled else b""))
    assert re.search(rb'R_(?:AARCH64|X86_64)_GLOB_DAT\s+\w+\s+witness\s+\+ 0',
                     run("readelf", "-Wr", src).stdout)
    return src.read_bytes()


def symbol_rows(data, ss, name):
    rows = []
    for _, table in ss:
        if table[1] in (2, 11):
            names = ss[table[6]][1][4]
            for at in range(table[4], table[4] + table[5], table[9]):
                if READERS["spelling"](data, names + struct.unpack_from("<I", data, at)[0]) == name:
                    rows.append(at)
    return rows


def original(raw, delta, tag=29):
    data = bytearray(raw)
    ps, ss = READERS["rows"](data)
    fields, *_, pool = READERS["roots"](data, ps, ss)
    old, pos = next((v, pos) for k, v, pos in fields if k == tag)
    assert READERS["spelling"](pool, old) == {29:b"A", 1:b"libchoice.so"}[tag] and pool.index(b"B\0") != old
    index, _, dyn = sections(data, ss)[b".dynamic"]
    rows = symbol_rows(data, ss, b"witness")
    assert len(rows) == 2
    for at in rows:
        data[at + 4] &= 0xf0  # STT_NOTYPE still binds through GLOB_DAT.
        struct.pack_into("<HQQ", data, at + 6, index, dyn[3] + pos - dyn[4] + delta, 0)
    return data, data[pos + delta]


def observe(file):
    program = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); assert (d.A(),d.B()) == (51,73); print(d.call(),d.observed())"
    return tuple(map(int, run(sys.executable, "-c", program, file, cwd=file.parent).stdout.split()))


def swap_names(raw):
    """Keep each symbol ordinal and the original RUNPATH operand. Exchange only spellings and their symbol uses."""
    data = bytearray(raw)
    ps, ss = READERS["rows"](data)
    fields, _, _, pool_at, start, pool = READERS["roots"](data, ps, ss)
    old, = [v for k, v, _ in fields if k == 29]
    new = pool.index(b"B\0")
    assert pool[old:old+2] == b"A\0" and old != new
    indices = {old: new, new: old}
    moved = []
    for _, s in ss:
        if s[1] != 11 or ss[s[6]][0] != pool_at:
            continue
        for at in range(s[4], s[4] + s[5], s[9]):
            name, = struct.unpack_from("<I", data, at)
            if name in indices:
                struct.pack_into("<I", data, at, indices[name])
                moved.append((name, s[3]+at-s[4]))
    assert sorted(dict(moved)) == sorted(indices)
    data[start+old], data[start+new] = data[start+new], data[start+old]
    return data, dict(moved)[old]


def stored_byte(file, address):
    child = """import ctypes as c, sys
d = c.CDLL(sys.argv[1]); info = (c.c_void_p * 4)()
assert c.CDLL(None).dladdr(c.cast(d.A,c.c_void_p), c.byref(info))
print(c.c_ubyte.from_address(info[1] + int(sys.argv[2])).value)"""
    return int(run(sys.executable, "-c", child, file, str(address), cwd=file.parent).stdout)


def check(root, tool, policy, raw, proof=None):
    for delta in (0, 1):
        src, out = root / "original.so", root / "edited.so"
        data, held = original(raw, delta)
        src.write_bytes(data)
        assert observe(src) == (31, held)
        feasible = root / "permuted.so"
        swapped, symbol_index_address = swap_names(data)
        feasible.write_bytes(swapped)
        before, after = (stored_byte(f, symbol_index_address) for f in (src, feasible))
        assert before != after
        print("same exported A and B, independently read st_name byte", before, after)
        assert observe(feasible) == (79, held)
        assert run(tool, "--print-rpath", feasible).stdout == b"B\n"
        repeated = root / "permuted-again.so"
        run(tool, "--set-rpath", "B", "--output", repeated, feasible)
        assert observe(repeated) == (79, held)
        # GNU lookup now succeeds using provider B alone. Removing only B reverses that distinction.
        for removed in ("A", "B"):
            provider, saved = root / removed / "libchoice.so", root / removed / "saved"
            provider.rename(saved)
            try:
                works, fails = (feasible, src) if removed == "A" else (src, feasible)
                assert observe(works)[1] == held
                try:
                    observe(fails)
                except subprocess.CalledProcessError as error:
                    assert b"libchoice.so" in error.stderr
                else:
                    raise AssertionError("ran without its provider")
            finally:
                saved.rename(provider)
        reference = None
        for flags in [[], ["--print-rpath"]]:
            out.write_bytes(b"previous output")
            r = subprocess.run([tool, *flags, "--set-rpath", "B", "--output", out, src],
                               capture_output=True, cwd=root, env=ENV)
            assert src.read_bytes() == data
            if r.returncode:
                assert not delta and policy in ("retains", "observe") and r.returncode == 1
                assert out.read_bytes() == b"previous output"
                current = (r.returncode, r.stderr)
                print(tool.name, delta, flags, "refused")
            else:
                assert r.stdout == (b"A\n" if flags else b"")
                assert run(tool, "--print-rpath", out).stdout == b"B\n"
                if proof and not flags:
                    run("lake", "env", "lean", "--run", Path(__file__).with_name("IndexedEffect.lean").resolve(),
                        src, out, "B", cwd=proof)
                live = observe(out)
                assert live[0] == 79
                if policy != "observe":
                    assert (live[1] == held) == (delta == 1 or policy in ("retains", "realizes")), live
                again = root / "again.so"
                run(tool, "--set-rpath", "B", "--output", again, out)
                assert observe(again) == live
                current = (0, out.read_bytes())
                print(tool.name, delta, flags, "original", (31, held), "published", live)
            if reference is not None:
                assert reference == current
            reference = current


def check_needed(root, tool, policy, raw):
    # KEEP RUNPATH=A; make A/B a second provider for the new DT_NEEDED name B.
    shutil.copyfile(root/"B/libchoice.so", root/"A/B")
    for delta in (0, 1):
        data, held = original(raw, delta, tag=1)
        src, out = root/"needed.so", root/"needed-edited.so"
        src.write_bytes(data)
        assert observe(src) == (31, held)
        fields, _, _, _, start, pool = READERS["roots"](data, *READERS["rows"](data))
        old, = [idx for tag,idx,_ in fields if tag == 1]
        assert pool[old:old+13] == b"libchoice.so\0"
        fitting = bytearray(data)
        fitting[start+old:start+old+2] = b"B\0"
        feasible = root/"fitting.so"
        feasible.write_bytes(fitting)
        assert run(tool, "--print-needed", feasible).stdout == b"B\n" and observe(feasible) == (79, held)
        prior = None
        for flags in [[], ["--print-needed"]]:
            out.write_bytes(b"previous output")
            result = subprocess.run([tool,*flags,"--replace-needed","libchoice.so","B","--output",out,src],
                                    cwd=root,env=ENV,capture_output=True)
            if result.returncode:
                assert result.returncode == 1 and delta == 0 and policy in ("retains", "observe"), result.stderr
                assert out.read_bytes() == b"previous output"
                current = (1, result.stderr)
                print(tool.name, "NEEDED", delta, flags, "refused")
            else:
                assert result.stdout == (b"libchoice.so\n" if flags else b"")
                assert run(tool, "--print-needed", out).stdout == b"B\n"
                value = observe(out)
                assert value[0] == 79
                if policy != "observe":
                    assert (value[1] == held) == (delta == 1 or policy in ("retains", "realizes")), value
                current = (0, out.read_bytes())
                print(tool.name, "NEEDED", delta, flags, (31,held), value, "stdout",result.stdout)
            if prior is not None: assert prior == current
            prior = current

def check_enrolled(root, tool, raw):
    # Both originals watch the low RUNPATH byte. A second exported object exposes
    # one byte of A's st_name to a process. Vary just which byte that object names.
    source, held = original(raw, 0)
    ss = READERS["rows"](source)[1]
    section, _, _ = sections(source, ss)[b".dynsym"]
    _, index_va = swap_names(source)
    for delta in (0, 1):
        data = bytearray(source)
        rows = symbol_rows(data, ss, b"encoded")
        assert len(rows) == 2
        for at in rows:
            assert data[at + 4] % 16 == 1
            struct.pack_into("<HQQ", data, at + 6, section, index_va + delta, 1)
        src, proposed, out = (root/n for n in ("original.so", "swapped.so", "actual.so"))
        src.write_bytes(data)
        proposed.write_bytes(swap_names(data)[0])
        def enrolled(file):
            probe = "import ctypes as c,sys;print(c.c_ubyte.in_dll(c.CDLL(sys.argv[1]),'encoded').value)"
            return int(run(sys.executable, "-c", probe, file, cwd=root).stdout)
        old = enrolled(src)
        assert observe(src) == (31, held) and observe(proposed) == (79, held)
        assert (enrolled(proposed) == old) == (delta == 1)
        out.write_bytes(b"previous output")
        edit = subprocess.run([tool, "--set-rpath", "B", "--output", out, src], capture_output=True, env=ENV)
        if edit.returncode:
            assert edit.returncode == 1 and out.read_bytes() == b"previous output"
        else:
            assert observe(out) == (79, held) and enrolled(out) == old
        print("enrolled st_name byte", delta, "original", old, "swap", enrolled(proposed),
              "ordinary", "refused" if edit.returncode else "published")



def check_marked(root, tool, reference, policy):
    from needed_cache import observations

    cached, src, out, probe = (root / name for name in ("cached.so", "marked.so", "edited.so", "probe"))
    run(reference, "--build-resolution-cache", "--output", cached, root / "package.so", cwd=root)
    notes = runpy.run_path(str(ROOT / "editor/tests/resolution_note.py"))["NOTES"]
    main = r'''
int main(int argc, char **argv) {
    void *d = dlopen(argv[1], RTLD_NOW);
    if (!d || !dl_iterate_phdr(notes, argv[1])) return 1;
    int (*call)(void) = dlsym(d, "call"), (*observed)(void) = dlsym(d, "observed");
    if (!call || !observed) return 2;
    printf("%d %d\n", call(), observed());
}
'''
    run("cc", "-x", "c", "-", "-ldl", "-o", probe, input=(notes + main).encode())
    with chdir(root):
        for delta in (0, 1):
            data, held = original(cached.read_bytes(), delta)
            src.write_bytes(data)
            _, live, named, mapped = observations(probe, src)
            assert live == (31, held) and named == mapped == [b"libchoice.so\0?A\0\0"]
            out.write_bytes(b"previous output")
            edit = subprocess.run([tool, "--set-rpath", "B", "--output", out, src], capture_output=True, env=ENV)
            assert src.read_bytes() == data and not edit.stdout
            if edit.returncode:
                assert policy in ("retains", "observe") and edit.returncode == 1 and out.read_bytes() == b"previous output"
                print("marked", delta, "refused")
            else:
                _, value, new_named, new_mapped = observations(probe, out)
                expected = named if policy == "reproduce" else []
                assert new_named == new_mapped == expected and value[0] == 79
                assert policy == "observe" or value[1] == held
                print("marked", delta, live, value, "descriptors", new_mapped)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", type=Path, default=COMMAND)
    parser.add_argument("--policy", choices=["reproduce", "retains", "realizes", "observe"], default="retains")
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--needed", action="store_true", help="exercise dependency replacement instead of path SET")
    parser.add_argument("--enrolled-index", action="store_true", help="also expose a symbol-name index through an ELF object")
    parser.add_argument("--marked", action="store_true", help="check named and mapped resolution caches on SET")
    parser.add_argument("--path-proof", type=Path, help="check published SET files against the Lean theory in DIR")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-path-operand-") as tmp:
        work = Path(tmp)
        raw = package(work, args.enrolled_index)
        tool = upstream(work) if args.upstream else args.tool.resolve()
        if args.marked:
            check_marked(work, tool, tool if args.upstream else upstream(work), args.policy)
        elif args.enrolled_index:
            check_enrolled(work, tool, raw)
        elif args.needed:
            check_needed(work, tool, args.policy, raw)
        else:
            check(work, tool, args.policy, raw, args.path_proof.resolve() if args.path_proof else None)
