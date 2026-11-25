"""Reuse the offered SONAME of an edited, already-loaded DSO to serve another client."""
import ctypes
import os
from pathlib import Path
import struct
import sys
import tempfile

import retained
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from compare import WORLD, compile_reader, facts
from metadata import client, provider
from native import locate, REPO

def observe(subject, user):
    early = ctypes.CDLL(subject, mode=os.RTLD_LOCAL | os.RTLD_NOW)
    later = ctypes.CDLL(user, mode=os.RTLD_LOCAL | os.RTLD_NOW)
    address = ctypes.cast(later.call, ctypes.c_void_p).value
    chosen = Path(os.fsdecode(locate(address).fname))
    print(early.call(), early.retained(), later.use(), "resident" if chosen.samefile(subject) else "disk")
    assert chosen.samefile(subject) or chosen.samefile(Path(user).parent / "versions.so")

def check_reader_compatibility(roots, env):
    path = "research/denotation/package-binding/ElfInput.lean"
    before = retained.run("git", "-C", REPO, "show", "cea61fd95:" + path).stdout
    start = before.index("private def readBy")
    assert (REPO / path).read_text().startswith(before[:start])
    original = before[start:before.index("/-- Read a direct RUNPATH package")]
    (roots/"Conserves.lean").write_text("""import ElfInput
namespace PackageBinding.ElfInput
open Editor Header
open private mapped unique from Editor.Dynamic
open private region demands E from ElfInput
""" + original + """example (b : ByteArray) (ns : List Name) :
    read b ns = readBy (fun _ n => n) b ns := rfl
example (b : ByteArray) (sites : List Nat) :
    readSlots b sites = readBy (fun a _ => a) b sites := rfl
end PackageBinding.ElfInput
""")
    retained.run("lean", "-DwarningAsError=true", "-o", "Conserves.olean", "Conserves.lean", env=env, cwd=roots)


def competing_offers(src, output, first, last):
    raw = bytearray(src.read_bytes())
    sections = retained.sections(raw)
    dyn, strings = sections[".dynamic"], sections[".dynstr"]
    tags = {struct.unpack_from("<Q", raw, i)[0]: i for i in range(dyn[4], dyn[4] + dyn[5], 16)}
    pool = raw[strings[4]:strings[4]+strings[5]]
    # DT_RELACOUNT is the optional leading-relative fast path for DT_RELA.
    assert tags[14] < tags[0x6ffffff9] < tags[0]
    def site(value):
        return len(pool) + 100 if value == "unread" else pool.index(value.encode() + b"\0")
    if first is None:
        struct.pack_into("<QQ", raw, tags[14], 24, 0)  # DT_BIND_NOW, already eager here.
    else:
        struct.pack_into("<QQ", raw, tags[14], 14, site(first))
        struct.pack_into("<QQ", raw, tags[0x6ffffff9], 14, site(last))
    output.write_bytes(raw)


def check(w):
    raw, field, ix, _, _ = retained.prepare(w)
    src = bytearray(raw)
    struct.pack_into("<Q", src, field, ix+3)
    original = w / "original.so"
    original.write_bytes(src)
    ok, changed = w / "retained.so", w / "changed.so"
    retained.run(retained.EDITOR, "--replace-needed", retained.OLD, retained.NEW, "--set-rpath", retained.MOVED, "--output", ok, original)
    retained.run(retained.EDITOR, "--set-soname", "revision.so", "--output", changed, ok)
    down = w / "down"
    down.mkdir()
    (down/"offer.c").write_text("int call(void) { return 91; }")
    (down/"use.c").write_text("extern int call(void); int use(void) { return call(); }")
    retained.run("cc","-shared","-fPIC","-nostdlib","offer.c","-Wl,-soname,versions.so","-o","versions.so",cwd=down)
    retained.run("cc","-shared","-fPIC","-nostdlib","use.c","-L.","-l:versions.so","-Wl,-rpath,$ORIGIN","-o","use.so",cwd=down)
    files = {"resident": provider(ok), "versioned": provider(w/"new"/retained.NEW), "disk": provider(down/"versions.so")}
    files["resident"]["soname"] = "alias-is-read-from-the-emitted-requester"
    roots = w / "lean"
    roots.mkdir()
    env, _ = compile_reader(roots)
    check_reader_compatibility(roots, env)
    retained.run("lean", "-DwarningAsError=true", "-o", roots/"Consumer.olean", "Consumer.lean", env=env, cwd=HERE)
    slot = client(ok,"api")["slot"]
    script = ["import Consumer","open PackageBinding", *facts(files), WORLD, """
def main (args : List String) : IO Unit := do
  if let ["stripped",file,original,site] := args then
    let some k := site.toNat? | throw (IO.userError "invalid slot")
    let a ← IO.FS.readBinFile file
    let b ← IO.FS.readBinFile original
    unless (← IO.ofExcept (ElfInput.readSlots a [k])) == (← IO.ofExcept (ElfInput.readSlots b [k])) do
      throw (IO.userError "GNU strip changed a demand")
    let .error reason := Editor.Dynamic.soname a true | throw (IO.userError "expected section-based reader refusal")
    unless (← IO.ofExcept (ElfInput.soname a)) == (← IO.ofExcept (ElfInput.soname b)) do
      throw (IO.userError "GNU strip changed a mapped offer")
    IO.println reason
    return
  let [file,next,site] := args | throw (IO.userError "missing arguments")
  let some k := site.toNat? | throw (IO.userError "invalid slot")
  let w := world [(("$ORIGIN/new".toUTF8,"librevision.so".toUTF8),1),(("$ORIGIN".toUTF8,"versions.so".toUTF8),2)] [] []
  let (alias,[first],[selected]) ← IO.ofExcept <| laterLoads w (← IO.FS.readBinFile file) (← IO.FS.readBinFile next) file.toUTF8 0 [k]
    | throw (IO.userError "unexpected import or dependency count")
  IO.println s!"{alias.bind String.fromUTF8? |>.getD "(absent)"} {first.named} {first.defining} {first.value} {w.object selected}"
"""]
    (roots/"Both.lean").write_text("\n".join(script))
    second = down / "use.so"
    stripped_second = down / "no-sections.so"
    retained.run("objcopy", "--strip-section-headers", second, stripped_second)
    cases = [(ok, second, "versions.so", "resident", 35), (changed, second, "revision.so", "disk", 91)]
    for src, alias, election, answer in ((ok,"versions.so","resident",35),(changed,"revision.so","disk",91)):
        stripped = w / ("stripped-" + src.name)
        retained.run("objcopy", "--strip-section-headers", src, stripped)
        saw = retained.run("lean","--run","Both.lean","stripped",stripped,src,str(slot),env=env,cwd=roots).stdout.strip()
        assert saw == "unsupported ELF table", saw
        cases.append((stripped, stripped_second, alias, election, answer))
    for name, first, last, alias, election, answer in [
        ("second-is-offer", "revision.so", "versions.so", "versions.so", "resident", 35),
        ("second-is-other", "versions.so", "revision.so", "revision.so", "disk", 91),
        ("unread-first", "unread", "versions.so", "versions.so", "resident", 35),
        ("no-offer", None, None, "(absent)", "disk", 91),
    ]:
        path = w / (name + ".so")
        competing_offers(ok, path, first, last)
        cases.append((path, second, alias, election, answer))
    offset, = [v for name,vers,v in files["versioned"]["definitions"] if (name,vers)==("api","V1")]
    for subject, user, alias, election, answer in cases:
        got = retained.run("lean","--run","Both.lean",subject,user,str(slot),env=env,cwd=roots).stdout.strip()
        native = retained.run(sys.executable,"-B",__file__,"--observe",subject,user,env={"PATH":os.defpath}).stdout.strip()
        assert got == f"{alias} versioned versioned {offset} {election}", got
        assert native == f"35 3 {answer} {election}", native
        print(subject.name, user.name, got, native)

if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe"]:
        observe(*sys.argv[2:])
    else:
        with tempfile.TemporaryDirectory(prefix="patchelf-later-dso-") as tmp:
            check(Path(tmp))
