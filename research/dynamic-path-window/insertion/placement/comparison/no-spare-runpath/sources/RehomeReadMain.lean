import RehomeSymbolSelection
open ElfDenotation Growth LocalRoles RoleCore

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "INPUT")
  let src := Buffer.ofByteArray (← IO.FS.readBinFile file)
  let (paths,other) ← IO.ofExcept (RunpathChoice.observe src)
  let wide ← IO.ofExcept (SelectedSymbols.observe src)
  let symbols ← IO.ofExcept (RuntimeSymbolSelection.observeNames src)
  unless symbols = wide.map Prod.fst do throw (IO.userError "ordered symbol-name readers disagree")
  let display (rs : List (Nat × Text)) := rs.map fun (tag,t) => (tag,t.val.map UInt8.toNat)
  let names := symbols.map fun name => match name with
    | .noName => none
    | .named t => some (t.val.map UInt8.toNat)
  IO.println (repr (display paths,display other))
  IO.println (repr names)
