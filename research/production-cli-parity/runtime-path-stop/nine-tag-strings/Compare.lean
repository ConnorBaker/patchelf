import Patchelf.Elf.PathSymbolNames
open Patchelf.Elf.ClassView
def main (args : List String) : IO Unit := do
  let [source,target,wanted] := args | throw <| IO.userError "SOURCE TARGET true|false"
  let some old ← IO.ofExcept (pathNameRoles (← IO.FS.readBinFile source)) | throw <| IO.userError "no source roles"
  let some out ← IO.ofExcept (pathNameRoles (← IO.FS.readBinFile target)) | throw <| IO.userError "no target roles"
  let equal := old.withoutPaths == out.withoutPaths
  unless (toString equal) == wanted do throw <| IO.userError s!"unexpected retained strings equality: {equal}"
  IO.println equal
