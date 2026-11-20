import Patchelf.Elf.ClassSymbolVersions

open Patchelf.Elf Patchelf.Elf.ClassView

def main (args : List String) : IO Unit := do
  let file :: requests := args | throw (IO.userError "expected an ELF and symbol names")
  let src ← IO.FS.readBinFile file
  let s ← IO.ofExcept (symbolVersionSource src)
  for request in requests do
    let wanted := [request.toUTF8]
    let words := s.words wanted
    let qualified ← if words.isEmpty then pure true else do
      let reads ← IO.ofExcept (s.resources src wanted)
      pure (decide (StoredNeeded.Licensed src words reads))
    match clearSymbolVersionsBytes src wanted with
    | .ok out =>
      if !qualified || !(words.all fun (cell,_) => s.view.format.read (cell.bytes out) 0 2 == 1) then
        throw (IO.userError "source admission or selected value differs")
      IO.println s!"{request} matches={words.length} qualified={qualified} identity={src == out}"
    | .error e =>
      if qualified then throw (IO.userError e)
      IO.println s!"{request} matches={words.length} qualified={qualified} refusal={e}"
