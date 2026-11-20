import SourceChoice
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open VersionWord.Joint
def main (args : List String) : IO Unit := do
  let [input,path] := args | throw (IO.userError "INPUT OUTPUT")
  let src ← IO.FS.readBinFile input
  let a := "libchoice.so".toUTF8
  let b := "other.so".toUTF8
  let pairs := [(b,a),(a,b)]
  let r ← IO.ofExcept (sufficient src pairs)
  let out ← IO.ofExcept (foreignReplaceWithSpelling src pairs 4096)
  IO.println s!"{r.fitted.words.length} source assignments, {out.size} published bytes"
  IO.FS.writeBinFile path out
