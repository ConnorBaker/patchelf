import Projection
open Editor Header Dynamic FirstNumeric
def main (args : List String) : IO Unit := do
  let [file,dst] := args | throw (IO.userError "source output")
  let input ← IO.FS.readBinFile file
  let output ← IO.FS.readBinFile dst
  let ⟨predicted,area,old,_⟩ ← IO.ofExcept (projected input)
  let fresh ← IO.ofExcept (prefixWords output)
  let same := predicted == output
  let site ← IO.ofExcept (prefixSite output)
  let agrees := site.1.entry.file == area
  unless same && agrees && fresh == (21,0)::old do throw (IO.userError s!"mismatch {same} {agrees}")
  IO.println s!"{area.pos}+{area.len}: {old.length}→{fresh.length}; complete file equals source construction"
