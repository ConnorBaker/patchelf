import SymbolChoiceSource
open ElfDenotation ElfDenotation.Growth ElfDenotation.LocalRoles
def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readBinFile path
    match SymbolRunpathChoice.observe (Buffer.ofByteArray src) with
    | .error e => IO.println (reprStr (path,e))
    | .ok ((ps,ks),ns) =>
      let rows := fun (rs : List (Nat × RoleCore.Text)) => rs.map fun (t,s) => (t,s.val)
      let names := ns.map fun n => match n with
        | .noName => (none : Option (List UInt8))
        | .named s => some s.val
      IO.println (reprStr (path,rows ps,rows ks,names))
