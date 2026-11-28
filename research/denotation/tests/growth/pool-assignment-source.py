"""Check the qualified joint pool assignment and its independent GNU route, using the retained linked packages."""
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
suite = runpy.run_path(str(here / "pool-assignment.py"))
gap, first, root = (suite[k] for k in ("gap", "first", "ROOT"))


def bounded_owner(w, src, run_lean):
    """Keep the resident name and indices fixed while varying DT_STRSZ across the terminator."""
    common = gap["common"]
    index = 271
    original_pool = common["roots"](src.read_bytes())[-1]
    resident = gap["gap"]["place"](src, bytes(index - len(original_pool)) + b"box", 932, w/"resident")
    raw = resident.read_bytes()
    fields, _, size_word, _, _, pool = common["roots"](raw)
    needed, = [pos for tag, _, pos in fields if tag == 1]
    owner_section, = [s for _, s in gap["rows"](raw)[1] if s[1] == 0x6ffffffe]
    assert pool[index:] == b"box\x00"
    files = []
    for bound in (271, 274, 275):
        proposed = bytearray(raw)
        struct.pack_into("<Q", proposed, size_word, bound)
        struct.pack_into("<Q", proposed, needed, index)
        struct.pack_into("<I", proposed, owner_section[4] + 4, index)
        file = w/f"bound-{bound}"
        file.write_bytes(proposed)
        files.append(file)
        env = common["ENV"] | {"LD_LIBRARY_PATH": str(src.parent)}
        assert gap["observe"](file, 96, env)[1] == (79, 46, 183)
        assert common["run"](root/"theory/.lake/build/bin/patchelf-theory", "--print-needed", file).stdout == b"box\n"
        assert b"File: box " in common["run"]("readelf", "-VW", file).stdout

    probe = w/"BoundedNames.lean"
    probe.write_text("""import ElfTheory.VersionOwners
open ElfTheory
def main (args : List String) : IO Unit := do
  for f in args do
    let src ← IO.FS.readBinFile f
    let names := VersionOwners.Runtime.observe src
    IO.println (repr ((VersionOwners.Runtime.route src).isSome,
      names.map fun xs => xs.countP fun row => row.2 == "box".toUTF8))
""")
    assert run_lean("--run", probe, *files).splitlines() == [
        b"(true, none)", b"(true, none)", b"(true, some 3)"]


def replay(w, lean):
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [w, root/"theory/.lake/build/lib/lean",
                                                               root/"editor/.lake/build/lib/lean"]))}
    def run(*args, ok=True):
        p = subprocess.run([lean, *args], cwd=w, env=env, capture_output=True)
        assert (p.returncode == 0) == ok, (args, p.stdout, p.stderr)
        return p.stdout + p.stderr

    source = here/"PoolAssignment.lean"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == 'a9886c322e59a048327623e96f7dc06ff2ca44b66e44cea3d391abd18386c578'
    driver = w/source.name
    shutil.copyfile(source, driver)
    subprocess.run(["patch", driver, here/"pool-assignment-source.patch"], cwd=w, check=True)
    shutil.copyfile(here/"PoolAssignmentSource.lean", w/"PoolAssignmentSource.lean")
    run("-DwarningAsError=true", "-o", w/"PoolAssignmentSource.olean", w/"PoolAssignmentSource.lean")

    def compare(src, request, old, new):
        path, name = w/"path", w/"replacement"
        path.write_bytes(request)
        name.write_bytes(new)
        args = (path, old, name)
        run("--run", source, src, w/"original-driver", *args)
        run("--run", driver, src, w/"proved", *args)
        data = (w/"proved").read_bytes()
        assert data == (w/"original-driver").read_bytes()
        print(src.name, len(data), hashlib.sha256(data).hexdigest(), flush=True)
        return args

    g, n = w/"gnu", w/"native"
    g.mkdir()
    n.mkdir()
    src = gap["common"]["build"](g)
    args = compare(src, gap["path"], "libold.so", b"box")
    bounded_owner(w, src, run)
    for byte in (660, 661, 662):
        result = run("--run", driver, src, w/"held", *args, str(byte), ok=byte == 662)
        assert byte == 662 or b"no original assignment" in result

    # Preserve all elected scalar and spelling demands. Break only the independent route.
    probe = w/"Version2.lean"
    anchor = "      let result ← PoolAssignmentSource.publication"
    extra = """      if let some owner := l.refs.find? (·.role == .owner) then
        let broken := ws ++ [(owner.word.pos-4,f.encode 2 2)]
        let words := (PoolAssignmentSource.assigned src broken l pool.file ⟨pos,blob.size⟩ ⟨slot,f.width⟩ n).isSome
        let route := (VersionOwners.Runtime.routeView (View.schedule src broken)).isSome
        dbg_trace "version at {owner.word.pos-4}, words={words}, routed={route}"
"""
    assert driver.read_text().count(anchor) == 1
    probe.write_text(driver.read_text().replace(anchor, extra + anchor))
    assert b"version at 656, words=true, routed=false" in run("--run", probe, src, w/"control", *args)

    original = src.read_bytes()
    fields, _, width, _, _, pool = gap["common"]["roots"](original)
    sections = gap["rows"](original)[1]
    dyn, = [s for _,s in sections if s[1] == 6]
    hdr, table = sections[dyn[6]]
    assert len(pool) == table[5] == 35 and original[table[4]+35] == 0 and any(k == 10 for k,_,_ in fields)
    for label, at in [("section36", hdr+32), ("loaded36", width)]:
        b = bytearray(original)
        struct.pack_into("<Q", b, at, 36)
        split = g/label
        split.write_bytes(b)
        compare(split, gap["path"], "libold.so", b"box")
    client = first.build(n, first.ZLIB)
    compare(client, first.RUNPATH.encode(), first.OLD, first.NEW.encode())
    public = n/"public"
    first.run(root/"theory/.lake/build/bin/patchelf-theory", "--set-rpath", first.RUNPATH,
              "--replace-needed", first.OLD, first.NEW, "--output", public, client)
    direct = n/"proved"
    shutil.copyfile(w/"proved", direct)
    direct.chmod(0o755)
    assert direct.read_bytes() != public.read_bytes()
    print("selected joint", public.stat().st_size, hashlib.sha256(public.read_bytes()).hexdigest(), flush=True)
    (n/"p").mkdir()
    provider = n/"p"/first.NEW
    shutil.copyfile(n/first.NEW, provider)
    for program in (direct, public):
        first.execute(program, provider, first.ZLIB, "1.3.2")
    provider.unlink()
    for program in (direct, public):
        first.unavailable(program, first.NEW)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-joint-source-") as d:
        replay(Path(d), sys.argv[1] if len(sys.argv) > 1 else "lean")
