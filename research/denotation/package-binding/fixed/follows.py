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
from native import locate

def observe(subject, user):
    early = ctypes.CDLL(subject, mode=os.RTLD_LOCAL | os.RTLD_NOW)
    later = ctypes.CDLL(user, mode=os.RTLD_LOCAL | os.RTLD_NOW)
    address = ctypes.cast(later.call, ctypes.c_void_p).value
    chosen = Path(os.fsdecode(locate(address).fname))
    print(early.call(), early.retained(), later.use(), "resident" if chosen.samefile(subject) else "disk")
    assert chosen.samefile(subject) or chosen.samefile(Path(user).parent / "versions.so")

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
    IO.println reason
    return
  let [file,next,site] := args | throw (IO.userError "missing arguments")
  let some k := site.toNat? | throw (IO.userError "invalid slot")
  let w := world [(("$ORIGIN/new".toUTF8,"librevision.so".toUTF8),1),(("$ORIGIN".toUTF8,"versions.so".toUTF8),2)] [] []
  let (alias,[first],[selected]) ← IO.ofExcept <| laterLoads w (← IO.FS.readBinFile file) (← IO.FS.readBinFile next) file.toUTF8 0 [k]
    | throw (IO.userError "unexpected import or dependency count")
  IO.println s!"{alias.bind String.fromUTF8? |>.getD ""} {first.named} {first.defining} {first.value} {w.object selected}"
"""]
    (roots/"Both.lean").write_text("\n".join(script))
    for subject, alias, election, answer in [(ok,"versions.so","resident",35),(changed,"revision.so","disk",91)]:
        assert client(subject,"api") == client(ok,"api")
        got = retained.run("lean","--run","Both.lean",subject,down/"use.so",str(slot),env=env,cwd=roots).stdout.strip()
        native = retained.run(sys.executable,"-B",__file__,"--observe",subject,down/"use.so",env={"PATH":os.defpath}).stdout.strip()
        offset, = [v for name,vers,v in files["versioned"]["definitions"] if (name,vers)==("api","V1")]
        assert got == f"{alias} versioned versioned {offset} {election}", got
        assert native == f"35 3 {answer} {election}", native
        print(got, native)
    stripped = w / "stripped.so"
    retained.run("objcopy","--strip-section-headers",ok,stripped)
    saw = retained.run("lean","--run","Both.lean","stripped",stripped,ok,str(slot),env=env,cwd=roots).stdout.strip()
    native = retained.run(sys.executable,"-B",__file__,"--observe",stripped,down/"use.so",env={"PATH":os.defpath}).stdout.strip()
    assert saw == "unsupported ELF table" and native == "35 3 35 resident", (saw,native)
    print("GNU strip", saw, native)

if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe"]:
        observe(*sys.argv[2:])
    else:
        with tempfile.TemporaryDirectory(prefix="patchelf-later-dso-") as tmp:
            check(Path(tmp))
