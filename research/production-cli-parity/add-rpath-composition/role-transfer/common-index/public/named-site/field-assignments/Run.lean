import ActualCaller
open Patchelf Elf CLI FieldAssignments
def main (args : List String) : IO UInt32 := do
  let [file,dest] := args | return 2
  try
    withProducer ordinary {values := [("--add-rpath",.inr "x".toUTF8),("--output",.inl dest)],files := #[file]}
      {outputPath := some ⟨dest⟩} ⟨file⟩
    return 0
  catch e => IO.eprintln e; return 1
