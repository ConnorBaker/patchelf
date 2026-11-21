import OrdinaryValidity
open Patchelf Patchelf.Elf ClassView StoredNeeded CanonicalFitting
def main (args : List String) : IO Unit := do
  let [file,want,dest,expected] := args | throw <| IO.userError "original text output expected"
  let src ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse src).mapError reprStr)
  let s ← IO.ofExcept (select {forceRpath := true} src want.toUTF8 pe.elf)
  let out := s.val.image {forceRpath := true} src want.toUTF8
  let test := OrdinaryValidity.selected s.val src want.toUTF8
  let status := match test with | .ok _ => "accepted" | .error e => e
  unless status == expected do throw <| IO.userError status
  if expected == "accepted" then IO.FS.writeBinFile dest out
  IO.println s!"{status}; source and actual image validator: {(validateBytes src).isOk} {(validateBytes out).isOk}"
