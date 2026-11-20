import SourceOne
open Patchelf.Elf Patchelf.Elf.NeededReplacement VersionWord.Joint
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    let old := "libchoice.so".toUTF8
    let text := "other.so".toUTF8
    match oneKey src old text with
    | .error why => IO.println s!"{path} refused={why}"
    | .ok _ =>
      let role ← IO.ofExcept (qualifySpelling src old text)
      let result ← IO.ofExcept (foreignReplaceWithSpelling src [(old,text)] 4096)
      IO.println s!"{path} certified-one realized-spelling={result == StoredNeeded.emit src role.words}"
