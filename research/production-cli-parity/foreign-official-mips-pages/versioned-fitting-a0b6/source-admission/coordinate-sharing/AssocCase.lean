import Assoc
open Patchelf.Elf ClassView MipsStationary
def main : IO Unit := do
  let pool := "A".toUTF8.push 0 ++ "B".toUTF8.push 0
  let before := #[(15,0)]
  let predicted := #[(15,2)]
  let text := "Z".toUTF8
  let .ok refs := refStrings pool before | throw (IO.userError "original")
  let .ok trial := predicted.filterMapM (sourceRef pool text) | throw (IO.userError "predicted")
  let guard := [trial,trial] == requested text [refs,refs]
  let same := (refStrings pool predicted).toOption == some refs
  unless guard && !same do throw (IO.userError "choice failed to discriminate")
  IO.println s!"original role association={guard}, projected rows' old lookups identical={same}"
