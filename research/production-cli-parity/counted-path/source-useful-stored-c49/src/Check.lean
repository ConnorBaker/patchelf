import Public
import Patchelf.CLI.Flags
import Patchelf.CLI.PathOccurrences
open Patchelf.Elf ClassView MappedPathSet CountedStored
def main (args : List String) : IO Unit := do
  let [input,operand,outdir] := args | throw <| IO.userError "source operand outdir"
  let src ← IO.FS.readBinFile input
  let raw ← IO.FS.readBinFile operand
  for force in [false,true] do
    for count in [6,7,8] do
      match original src raw force count with
      | .error why => IO.println s!"force={force} count={count} outside: {why}"
      | .ok _ => IO.println s!"force={force} count={count} formal-resource-admitted=true"
    let witness ← IO.ofExcept (originalWords src raw force)
    let s := witness.val.1
    let ws := witness.val.2
    let planned := StoredNeeded.emit src ws
    let candidate := checkRaw src s raw force planned
    let parsed ← IO.ofExcept ((parse src).mapError Patchelf.CLI.parseErrorMessage)
    let st : Patchelf.CLI.FlagFileState := ⟨.ofInput src parsed,none,none⟩
    let writer := fun page => do
      match ← (Patchelf.CLI.flagPathResult {forceRpath := force, pageSize := page} st raw).mapError Patchelf.CLI.CliError.message with
      | .bytes bytes => return bytes
      | _ => throw "expected search-path bytes"
    let evidence ← IO.ofExcept (Patchelf.CLI.PathOccurrences.evidence src raw force)
    let placed ← IO.ofExcept (evidence.place src raw force none writer)
    let output := outdir++"/c49-"++toString force++".so"
    IO.FS.writeBinFile output placed
    let bytes ← IO.FS.readBinFile output
    let some t ← IO.ofExcept (pathNameSource bytes) | throw <| IO.userError "target"
    IO.println s!"force={force} sourceResources=true changed={bytes != src}, planned={planned==bytes}, separate={s.worlds.map fun (p,rs) => (p,rs.length)}, activeObjects={repr (← IO.ofExcept (initialObjects src))}, retained={candidate.isOk} counted={retainsCounted t raw}"
