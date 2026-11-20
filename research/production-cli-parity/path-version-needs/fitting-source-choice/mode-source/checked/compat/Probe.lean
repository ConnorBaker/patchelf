import CheckedRange
open Patchelf.Elf ClassView StoredNeeded VersionSupport.PoolRecords
def main (args : List String) : IO Unit := do
  let [file,request,p,l,i,n,out] := args | throw <| IO.userError "arguments"
  let src ← IO.FS.readBinFile file
  let text ← IO.FS.readBinFile request
  let area : Span := ⟨p.toNat!,l.toNat!⟩
  let ix := i.toNat!
  let cap := n.toNat!
  match VersionSupport.Fitting.checkedFromPlan src text false area ix cap with
  | .error msg => throw <| IO.userError msg
  | .ok _ =>
    IO.FS.writeBinFile out (emit src (rangeWords src text area ix cap))
    IO.println s!"qualified {area.pos}+{ix}, cap {cap}"
