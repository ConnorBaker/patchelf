import FinishCertified
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def main (args : List String) : IO Unit := do
  let [policy,file,old,new,out] := args | throw (IO.userError "stored|fitted source old new output")
  let src ← IO.FS.readBinFile file
  let pairs := [(old.toUTF8,new.toUTF8)]
  let candidate ← IO.ofExcept <| match policy with
    | "fitted" => replaceSlot src new.toUTF8 false 4096 (some old.toUTF8)
    | "stored" => NeededReplacement.foreignStored src pairs
    | _ => .error "unknown candidate policy"
  let r ← IO.ofExcept (VersionWord.certifyFinish src candidate pairs new.toUTF8)
  IO.FS.writeBinFile out r.val
  IO.println "certified production finishForeign and both GNU observations"
