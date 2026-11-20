import Public
open Patchelf.Elf ClassView CountedStored
def main (args : List String) : IO Unit := do
  let [srcFile,rawFile] := args | throw <| IO.userError "source operand"
  let src ← IO.FS.readBinFile srcFile
  let raw ← IO.FS.readBinFile rawFile
  let some s ← IO.ofExcept (pathNameSource src) | throw <| IO.userError "unacquired"
  let some r := s.linked[0]? | throw <| IO.userError "no linked role"
  let n := r.rows.size
  for force in [false,true] do
    for count in [n,n+1] do
      match original src raw force count with
      | .error why => IO.println s!"{srcFile} force={force} count={count} refused {why}"
      | .ok _ => IO.println s!"{srcFile} force={force} count={count} admitted"
