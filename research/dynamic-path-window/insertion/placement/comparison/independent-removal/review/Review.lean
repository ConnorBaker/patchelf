import IndependentRemoval
open ElfDenotation Growth LocalRoles RoleCore
private def read (path : String) : IO Buffer := Buffer.ofByteArray <$> IO.FS.readBinFile path

private def same (source target : Buffer) : IO Unit := do
  let ((paths,other),names) ← IO.ofExcept (SymbolRunpathChoice.observe source)
  let ((paths',other'),names') ← IO.ofExcept (SymbolRunpathChoice.observe target)
  unless paths' == [] && other' == other && names' == names do throw (IO.userError "removal effect differs")
  IO.println s!"paths={paths.length}→0 other={other.length} names={names.length}"

private def tag (r : Except String α) : String :=
  match r with
  | .error e => e
  | .ok _ => "admitted"

def main (args : List String) : IO Unit := do
  match args with
  | ["triple",src,lean,up] =>
    let old ← read src
    same old (← read lean)
    same old (← read up)
  | ["policies",src] =>
    let old ← read src
    let c ← IO.ofExcept (SymbolRunpathChoice.capture old)
    IO.println s!"trailing={tag (CommonRemoval.tryTrailing c)}"
    IO.println s!"leading={tag (CommonRemoval.tryLeading c)}"
  | _ => throw (IO.userError "expected actions triple or policies")
