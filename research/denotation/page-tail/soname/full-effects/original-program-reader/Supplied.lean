import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [original,issued] := args | throw (IO.userError "original issued")
  let src ← IO.FS.readBinFile original
  let out ← IO.FS.readBinFile issued
  let a : FlagArgs := {values := [("--set-rpath",.inr "/different".toUTF8)]}
  let p ← IO.ofExcept ((parse src).mapError parseErrorMessage)
  let report := fun (label : String) (r : Except String Bool) => IO.println s!"{label}: {repr r}"
  report "publication" <| (pathOrNeededBytes a {} src out).map (fun b => b.1 == out)
  report "mapped notes" <| (checkMappedNotes p.elf src out).map (fun _ => true)
  let q ← IO.ofExcept ((parse out).mapError parseErrorMessage)
  report "registered program reads" <| (restorePathProgramReadsIn (pathProgramReads src p.elf) q.elf out).map (· == out)
