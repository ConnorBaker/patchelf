"""Read the same original DYNAMIC and string addresses after both ordinary editors."""
import os
import struct
import subprocess as sp
import sys
import tempfile
from pathlib import Path
from runpy import run_path

gold = run_path(str(Path(__file__).with_name("gold-path-root.py")))
args = sys.argv[1:]
array = None
if "--array" in args:
    i = args.index("--array")
    array = Path(args.pop(i+1)).resolve()
    args.pop(i)
small, broad, trial, *lean = (Path(arg).resolve() for arg in args)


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


def remove_after_append(work, tool):
    client, moved = work/"client", work/"relocated"
    raw = client.read_bytes()
    ph, words = dynamic(raw)
    tag = words[29][0]-8
    early = Path(os.fsdecode(sp.check_output([small, "--print-rpath", client]).strip()))
    late = moved/("r"*197)
    request = "$ORIGIN/"+late.name
    needed = sp.check_output([small, "--print-needed", client])
    def notes(file):
        b = file.read_bytes()
        return [b[s[4]:s[4]+s[5]] for _,s in gold["rows"](b)[1] if s[1] == 7]
    original_notes = notes(client)
    assert len(original_notes) == 3
    _, sections = gold["rows"](raw)
    section = next(i for i, (_, s) in enumerate(sections) if s[1] == 6)
    table, = [s for _, s in sections if s[1] == 2]
    spare = next(p for p in range(table[4], table[4]+table[5], 24) if raw[p+4] == 4)
    probe = work/"observe-tag.so"
    c = """
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
static int watch(struct dl_phdr_info *i, size_t n, void *args) {
  if (*i->dlpi_name) return 0;
  const ElfW(Dyn) *d = (const void *)(i->dlpi_addr + ROOT);
  int count = 0;
  for (; d->d_tag != DT_NULL; ++d) count += (d->d_tag == DT_RUNPATH);
  const unsigned char *p = (const void *)(i->dlpi_addr + TAG);
  fprintf(stderr, "TAGS %d %u %u\\n", count, p[0], p[1]);
  return 1;
}
__attribute__((constructor)) static void run(void) { dl_iterate_phdr(watch, NULL); }
"""
    sp.run(["cc","-fPIC","-shared","-x","c","-",f"-DROOT={ph[3]}",f"-DTAG={ph[3]+tag-ph[2]}","-o",probe],
           input=c.encode(),check=True)
    def live(src, library, expected, tags, provider=None):
        settings = {"LD_PRELOAD":str(probe),"LD_DEBUG":"bindings"}
        if library: settings["LD_LIBRARY_PATH"] = str(library)
        r = sp.run([src], cwd="/", env=gold["env"] | settings, capture_output=True)
        if expected is None:
            assert r.returncode == 127 and b"libdep.so.0" in r.stderr
            return
        assert (r.returncode,r.stdout) == (0,str(expected).encode()) and tags in r.stderr, r
        assert any(os.fsencode(provider or library or early) in line and b"`dep_value' [LIBDEP_1.0]" in line for line in r.stderr.splitlines())
        assert any(line.startswith(f"ROOT {ph[3]:x} ".encode()) for line in r.stderr.splitlines())
    for lane in [None, 0, 1]:
        src, added, removed = (moved/n for n in ("tag-source","tag-added","tag-removed"))
        b = bytearray(raw)
        if lane is not None:
            struct.pack_into("<BBHQQ", b, spare+4, 16, 0, section, ph[3]+tag-ph[2]+lane, 1)
        src.write_bytes(b)
        src.chmod(0o755)
        live(src, None, 42, b"TAGS 1 29 0")
        r = sp.run([tool,"--print-rpath","--add-rpath",request,"--output",added,src],capture_output=True,check=True)
        assert r.stdout == os.fsencode(early)+b"\n"
        added.chmod(0o755)
        masked = moved/"tag-masked"
        sp.run([trial,"--add-rpath",request,"--output",masked,src],check=True)
        assert added.read_bytes() == masked.read_bytes()
        live(added, None, 42, b"TAGS 1 29 0")
        first = early/"libdep.so.0"
        first.rename(work/"park-first")
        try:
            live(added, None, 73, b"TAGS 1 29 0", late)
        finally:
            (work/"park-first").rename(first)
        for command in [small, trial, broad, tool]:
            removed.write_bytes(b"CANARY")
            r = sp.run([command,"--print-rpath","--remove-rpath","--output",removed,added],capture_output=True)
            assert r.stdout == os.fsencode(early)+b":"+request.encode()+b"\n"
            if command in (small, trial) or (command == tool and lane == 0):
                assert r.returncode == 1 and removed.read_bytes() == b"CANARY"
            else:
                assert r.returncode == 0 and 29 not in dynamic(removed.read_bytes())[1]
                removed.chmod(0o755)
                assert sp.check_output([small,"--print-needed",removed]) == needed
                assert notes(removed) == original_notes
                live(removed, None, None, None)
                live(removed, late, 73, b"TAGS 0 30 0")
                a = dynamic(removed.read_bytes())[0]
                words = struct.iter_unpack("<QQ", removed.read_bytes()[a[2]:a[2]+a[5]])
                assert next(v for t,v in words if t == 0) == (0 if command == broad else dynamic(raw)[1][0x6fffffff][1])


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
    if array:
        remove_after_append(work, array)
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
