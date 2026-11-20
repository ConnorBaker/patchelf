import CheckedWinners
open Patchelf.Elf Patchelf.Research.OrderedQuery

def main (args : List String) : IO Unit := do
  let [src,dst,name,versionStr,oldProvider,newProvider] := args |
    throw (IO.userError "SOURCE TARGET NAME DEFINITION_INDEX OLD_PROVIDER NEW_PROVIDER")
  let some version := versionStr.toNat? | throw (IO.userError "invalid source-derived definition index")
  let s ← IO.FS.readBinFile src
  let t ← IO.FS.readBinFile dst
  let pairs := if oldProvider == newProvider then [] else [(oldProvider.toUTF8,newProvider.toUTF8)]
  let read := fun b p => (query b p name.toUTF8 (definedAt version)).map fun roles =>
    roles.map fun r => r.map fun hit => hit.map fun (i,row,_) =>
      (i,ClassView.Format.read ⟨false,false⟩ row 4 4)
  IO.println s!"source={repr (read s pairs)}"
  IO.println s!"target={repr (read t [])}"
  let check := MappedRequirements.check s t pairs
  match h : check with
  | .error e => IO.println s!"check=error {e}"
  | .ok () =>
    have _ := checked_winners (show MappedRequirements.check s t pairs = _ from h) name.toUTF8
      (definedAt version)
    IO.println "check=ok"
