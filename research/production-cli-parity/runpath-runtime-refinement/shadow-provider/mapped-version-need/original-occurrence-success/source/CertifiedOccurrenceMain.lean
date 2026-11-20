import OccurrenceCertified
open Patchelf.Elf.StoredNeeded
def main (args : List String) : IO Unit := do
  let mode :: source :: target :: [] := args | throw (IO.userError "one|swap INPUT OUTPUT")
  let a := "libchoice.so".toUTF8
  let b := "other.so".toUTF8
  let pairs := if mode == "swap" then [(b,a),(a,b)] else [(a,b)]
  let src ← IO.FS.readBinFile source
  let r ← IO.ofExcept (VersionWord.Joint.certify src pairs)
  IO.FS.writeBinFile target (emit src r.words)
