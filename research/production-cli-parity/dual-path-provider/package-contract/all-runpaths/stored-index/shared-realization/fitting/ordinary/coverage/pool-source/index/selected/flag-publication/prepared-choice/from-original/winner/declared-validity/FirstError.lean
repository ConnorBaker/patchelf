import ValidPairLaw
open Patchelf Elf CLI
def main (args : List String) : IO Unit := do
  let [file,bad] := args | throw (IO.userError "SOURCE INVALID")
  let s ← IO.FS.readBinFile file
  let candidate ← IO.FS.readBinFile bad
  let a : FlagArgs := {flags:=["--force-rpath"],values:=[("--output",.inl ""),("--set-rpath",.inr "different-spelling".toUTF8)]}
  let o : Options := {forceRpath:=true}
  let old := (pathCandidate a o s candidate).map fun _ => ()
  let checked := (pathBytes a o s candidate).map fun _ => ()
  IO.println s!"validation {repr ((validateBytes candidate).mapError (·.message))}; former {repr old}; new {repr checked}"
