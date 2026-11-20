import SourceSpellingRole
open Patchelf.Elf Patchelf.Elf.NeededReplacement VersionWord.Joint
def main (fs : List String) : IO Unit := do
  for path in fs do
    let src ← IO.FS.readBinFile path
    let old := "libchoice.so".toUTF8
    let text := "other.so".toUTF8
    match qualifySpelling src old text with
    | .error e => IO.println s!"{path} refusal={e}"
    | .ok p =>
      let actual ← IO.ofExcept (foreignReplaceWithSpelling src [(old,text)] 4096)
      IO.println s!"{path} accepted writes={p.words.length} publicEqual={actual == StoredNeeded.emit src p.words}"
