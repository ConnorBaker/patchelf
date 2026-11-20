import RawMode
open Patchelf.Elf OriginalComparison.ForceCLI

def main (args : List String) : IO Unit := do
  let [mode,text,key,dest,file] := args | throw (IO.userError "MODE TEXT KEY DEST FILE")
  let src ← IO.FS.readBinFile file
  match observedCommand src text dest file [⟨key.toUTF8,true,false⟩] (mode == "forced") with
  | .error why => throw (IO.userError why)
  | .ok ⟨p,_⟩ =>
    let out := StoredNeeded.emit src p.plan.words
    IO.FS.writeBinFile dest out
    IO.println (repr ("qualified",NixReference.query src key.toUTF8,NixReference.query out key.toUTF8))
