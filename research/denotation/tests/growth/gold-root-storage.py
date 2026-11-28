"""Read the same original DYNAMIC and string addresses after both ordinary editors."""
import os
import struct
import subprocess as sp
import sys
import tempfile
from pathlib import Path
from runpy import run_path

gold = run_path(str(Path(__file__).with_name("gold-path-root.py")))
small, broad, trial, *lean = (Path(arg).resolve() for arg in sys.argv[1:])


def dynamic(raw):
    ps, _ = gold["rows"](raw)
    [d] = [p for _, p in ps if p[0] == 2]
    fields = {}
    for at in range(d[2], d[2]+d[5], 16):
        tag, value = struct.unpack_from("<QQ", raw, at)
        if tag == 0:
            break
        fields[tag] = at+8, value
    return d, fields


def edit(tool, src, dst, succeeds):
    dst.write_bytes(b"CANARY")
    r = sp.run([tool, "--add-rpath", gold["long"], "--output", dst, src], capture_output=True)
    assert (r.returncode == 0) == succeeds, r
    if succeeds:
        dst.chmod(0o755)
    else:
        assert dst.read_bytes() == b"CANARY"


with tempfile.TemporaryDirectory(prefix="elf-gold-root-") as directory:
    work = Path(directory)
    gold["compare"](work, small, trial)
    source, result, other = work/"property-fail-2085591-11/app", work/"broader", work/"reference"
    edit(broad, source, other, True)
    original, selected, broader = (p.read_bytes() for p in (source, result, other))
    d, fields = dynamic(original)
    assert len(original) == len(selected) == len(broader) and d[5] == 576
    assert selected[d[2]:d[2]+d[5]] == broader[d[2]:d[2]+d[5]]
    allowed = {at+i for tag in (5, 10, 29) for at, _ in [fields[tag]] for i in range(8)}
    assert len(allowed) == 24
    assert all(original[i] == selected[i] for i in range(d[2], d[2]+d[5]) if i not in allowed)
    old = sp.check_output([small, "--print-rpath", source]).rstrip(b"\n")
    sites = [dynamic(b)[1][5][1]+fields[29][1] for b in (original, selected)]
    ps, tables = gold["rows"](selected)
    assert all(any(p[0] == 1 and p[2] == p[3] and p[3] <= a and a+len(old) < p[3]+p[5]
                   for _, p in ps) for a in sites)
    assert {i for i in range(len(selected)) if selected[i] != broader[i]} == {
        p+i for p in sites for i, char in enumerate(old) if char != ord("X")}
    watch = work/"storage.so"
    c = r"""
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
static int read_main(struct dl_phdr_info *p, size_t n, void *unused) {
    (void)n; (void)unused;
    if (*p->dlpi_name) return 0;
    const char *base = (const char *)p->dlpi_addr;
    fprintf(stderr, "%s\n%s\n", base+OLD, base+COPY);
    return 1;
}
__attribute__((constructor)) static void report(void) { dl_iterate_phdr(read_main, NULL); }
"""
    sp.run(["cc", "-Wall", "-Werror", "-shared", "-fPIC", "-x", "c", "-", "-o", watch,
            f"-DOLD={sites[0]}", f"-DCOPY={sites[1]}"], input=c.encode(), check=True)
    for tool_file, name in [(result, old), (other, b"X"*len(old))]:
        for mode in [{}, {"LD_BIND_NOW":"1"}]:
            q = sp.run([tool_file], env=gold["env"] | mode | {"LD_PRELOAD": str(watch)},
                       capture_output=True, check=True, cwd="/")
            assert q.stdout == b"42" and q.stderr == (name+b"\n")*2, q
    # The selected reader also subscribes visible global and weak STT_NOTYPE objects.
    tab, = [s for _, s in tables if s[1] == 2]
    src_alias = (work/"lane0").read_bytes()
    row, = [p for p in range(tab[4], tab[4]+tab[5], 24) if original[p:p+24] != src_alias[p:p+24]]
    for binding in (0, 1, 2):
        b = bytearray(src_alias)
        b[row+4:row+6] = bytes([16*binding, 0])
        inp = work/f"notype-{binding}"
        inp.write_bytes(b)
        edit(trial, inp, work/"checked", binding == 0)
        edit(broad, inp, work/"checked", True)
    print(f"Matched 576 DYNAMIC bytes; live string residues differ at {sites} for {len(old)} bytes each.")
    if lean:
        prior = sp.check_output(["git", "-C", gold["repo"], "show",
                                 "b978cf597:theory/ElfTheory/PoolUses.lean"], text=True)
        original = prior[prior.index("private def objectAt"):prior.index("private def symbolNames")]
        original += prior[prior.index("def objectsWith"):prior.index("abbrev objectsFor")]
        original = original.replace("objectAt", "originalAt").replace("symbolObjects", "originalTable").replace("objectsWith", "originalWith")
        check = work/"OriginalObjects.lean"
        check.write_text("""import ElfTheory.PoolUses
import Batteries.Tactic.OpenPrivate
namespace LegacyObjects
open Editor.Header Acquisition ElfTheory
open private symbolDomain unique symbolNames from ElfTheory.PoolUses
open NeededRead (mapped)
abbrev Object := PoolUses.Object
""" + original + """
example (untyped targets size ps ss f rows) :
    PoolUses.objectsWith untyped targets size ps ss f rows =
      originalWith untyped targets size ps ss f rows := by rfl
end LegacyObjects
""")
        sp.run([*lean, "-DwarningAsError=true", check], check=True)
