import Patchelf.Elf.NeededSpelling

open Patchelf.Elf.NeededReplacement

def main (args : List String) : IO Unit := do
  let [manifest, operands] := args | throw <| IO.userError "expected manifest and operand directory"
  let name := fun (key : String) => IO.FS.readBinFile (System.FilePath.mk operands / key)
  for row in (← IO.FS.readFile manifest).splitOn "\n" do
    if row.isEmpty then continue
    let label :: source :: target :: mode :: keys := row.splitOn "\t" | throw <| IO.userError row
    let mut pairs := []
    for item in keys do
      let [a,b] := item.splitOn "," | throw <| IO.userError item
      pairs := (← name a, ← name b) :: pairs
    let src ← IO.FS.readBinFile source
    let result := foreignReplaceWithSpelling src pairs.reverse 4096
    let matched ← match result with
      | .error _ => pure (mode == "refuse")
      | .ok dst => do pure (mode == "ok" && dst == (← IO.FS.readBinFile target))
    unless matched do throw <| IO.userError ("mismatch on " ++ label)
    IO.println label
