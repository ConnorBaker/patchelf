import Editor.FirstRunpath

open Editor.Dynamic

def main (args : List String) : IO Unit := do
  match args with
  | [file,"rows"] =>
    let rs ← IO.ofExcept (prefixWords (← IO.FS.readBinFile file))
    IO.println rs.length
  | [file,action,name] =>
    let (tag,operand) : Nat × (Nat ⊕ ByteArray) := match action with
      | "flag" => (flags1,.inl nodeflib)
      | "debug" => (21,.inl 0)
      | _ => (29,.inr name.toUTF8)
    match FirstRunpath.realize (← IO.FS.readBinFile file) tag operand with
    | .ok _ => IO.println "realized"
    | .error reason => IO.println reason
  | _ => throw <| IO.userError "expected file and an observation"
