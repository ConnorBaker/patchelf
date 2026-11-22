import NamedValidation
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.CLI
def main (args : List String) : IO Unit := do
  let [ordinary,symbol] := args | throw (IO.userError "ordinary and symbol-control files expected")
  let b ← IO.FS.readBinFile ordinary
  let ⟨_,r⟩ ← IO.ofExcept (RoleAppend.fromOriginal b "x".toUTF8)
  for code in [44,54,73] do
    let ws := r.words.map fun w => if w.1 == r.site.field then (w.1,encode r.plan.format w.1.len code) else w
    let model := PackageRpath.Wire.sourceModel b ws
    let actual := emit b ws
    let wanted := repr ((Run.dynStrings r.elf .runpath).map fun _ => String.fromUTF8? r.named)
    let predicted := model >>= fun q => (Run.dynStrings q.parsed.elf .runpath).map (List.map String.fromUTF8?)
    let final := (parse actual).mapError parseErrorMessage >>= fun q =>
      (Run.dynStrings q.elf .runpath).map (List.map String.fromUTF8?)
    IO.println s!"{code} wanted={wanted} predicted={repr predicted} fresh={repr final} validate={repr (validateBytes actual)}"
  let probe ← IO.FS.readBinFile symbol
  IO.println s!"symbol control: default={repr (validateBytes probe)} named={repr (validateBytesAtPools probe 14 14)} linkedSymbolPool={repr (validateBytesAtPools probe 14 13)}"
