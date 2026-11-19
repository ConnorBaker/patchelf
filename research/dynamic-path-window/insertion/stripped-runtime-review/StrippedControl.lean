import InsertionContext
open ElfDenotation Growth Growth.FormatSpec NameOnly.RuntimeCore
private def roots (source : Buffer) : Except String String := do
  let (order,h) ← runtimeHeader source
  let programs ← readPrograms source order h
  let dynamic ← readDynamic source order programs
  let [root] := programs.filter (fun p => p.kind.val == 2) | throw "DYNAMIC multiplicity"
  let got ← selector dynamic 3
  let value ← match got with
    | none => pure "absent"
    | some address => do
      let extent ← mapExtent source programs address 8
      let bytes ← ((GrowRead.readSpan (⟨extent.offset⟩ : Span 8)).run source).value
      pure s!"{address}/{extent.offset}/{(scalar64 order bytes).toNat}"
  return s!"root={root.address.val};live={dynamic.length};pltgot={value}"
private def old (source : Buffer) : String :=
  match DirectBoundary.readBoundary source with
  | .error e => "Boundary:error:"++e
  | .ok before =>
    let watch := match InsertionContext.watch source before with
      | .ok w => s!"ok:{w.address}/{w.size}"
      | .error e => "error:"++e
    let sites := match PathWindowEdit.qualifiedSites source before with
      | .ok (s,g,t) => s!"ok:{s}/{g}/{t}"
      | .error e => "error:"++e
    s!"Boundary:ok;watch={watch};qualifiedSites={sites}"
def main (args : List String) : IO Unit := do
  for file in args do
    let source := Buffer.ofByteArray (← IO.FS.readBinFile file)
    let runtime := match roots source with
      | .ok x => "ok:"++x
      | .error e => "error:"++e
    IO.println s!"{file}\truntime={runtime}\told={old source}"
