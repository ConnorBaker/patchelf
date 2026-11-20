import NeededAdmissionWitness
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.Research.NeededValidation

private def options : List String → Except String (List Names)
  | [] => pure []
  | a::b::xs => ((a.toUTF8,b.toUTF8)::·) <$> options xs
  | _ => throw "odd number of replacement arguments"

def main : List String → IO Unit
  | input::opts => do
    let src ← IO.FS.readBinFile input
    let result ← IO.ofExcept (witness src (← IO.ofExcept (options opts)))
    IO.println s!"source-qualified sparse words = {result.val.length}"
  | _ => throw (IO.userError "FILE [OLD NEW]...")
