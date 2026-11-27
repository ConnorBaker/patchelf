import ElfTheory.Addition

open Editor.Header ElfTheory

def main (args : List String) : IO Unit := do
  let [source,dest,name,lo,len,subscriber,width] := args | throw <| IO.userError "expected file, output, name, extent and subscriber"
  let number := fun (s : String) => (s.toNat?.elim (throw (IO.userError "invalid natural")) pure : IO Nat)
  let src ← IO.FS.readBinFile source
  let room : Area := ⟨← number lo, ← number len⟩
  let hold : Area := ⟨← number subscriber, ← number width⟩
  let some p := Addition.existing? src [name.toUTF8] room [hold] | throw <| IO.userError "no licensed placement"
  IO.FS.writeBinFile dest p.rows.output
