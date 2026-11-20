import Patchelf.Elf.NeededReplacement
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.NeededReplacement
def main (args : List String) : IO Unit := do
  let [input,stem] := args | throw (IO.userError "file stem")
  let src ← IO.FS.readBinFile input
  let pairs := [("libchoice.so".toUTF8,"other.so".toUTF8)]
  let mut reports := []
  for (id,candidate) in [("stored",foreignStored src pairs),
      ("slot",replaceSlot src "other.so".toUTF8 false 4096 (some "libchoice.so".toUTF8))] do
    match candidate with
    | .error why => reports := s!"{id}: {why}" :: reports
    | .ok c =>
      IO.FS.writeBinFile (stem++"."++id) c
      let retained := retainForeignOperands src c
      let finish := finishForeign src c pairs
      match finish with
      | .ok out => IO.FS.writeBinFile (stem++"."++id++".out") out
      | _ => pure ()
      reports := s!"{id} retain={repr retained}, before names={repr (checkForeignNames src c pairs)}, finish={repr (finish.map (·.size))}" :: reports
  let output ← IO.ofExcept (foreignReplace src pairs 4096)
  IO.FS.writeBinFile (stem++".public") output
  IO.println (repr reports.reverse)
