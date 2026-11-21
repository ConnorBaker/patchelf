import Patchelf.Main
open Patchelf Elf CLI ClassView NeededReplacement
#eval do
  let src ← IO.FS.readBinFile "second"
  let old := "libfoo.so".toUTF8
  let newName := "libbar.so".toUTF8
  let a : FlagArgs := {values := [("--output",.inl "dest")], replacements := [(old,newName)]}
  let o : Options := {outputPath := some "dest"}
  let out ← IO.ofExcept (checkedProvider src [(old,newName)] 4096)
  publishPathOrNeeded a o "second" src out none (replacementAlternative a src) false
  IO.FS.writeBinFile "former-publication" (← IO.FS.readBinFile "dest")
  flagFile a o "second"
  IO.FS.writeBinFile "current-publication" (← IO.FS.readBinFile "dest")
