import Apps
open Patchelf.Elf.ClassView Patchelf.Research.Apps

def main (args : List String) : IO Unit := do
  let [roster] := args | throw (IO.userError "expected TSV")
  for line in (← IO.FS.readFile roster).splitOn "\n" do
    if line.isEmpty then continue
    let file :: fields := line.splitOn "\t" | throw (IO.userError "empty row")
    let qs ← fields.mapM fun item => do
      let [va,sz] := item.splitOn "," | throw (IO.userError "bad span")
      let some v := va.toNat? | throw (IO.userError "bad VA")
      let some width := sz.toNat? | throw (IO.userError "bad width")
      return Span.mk v width
    let src ← IO.FS.readBinFile file
    let o ← IO.ofExcept (origins src qs)
    let fmt (p : Nat × List Span) := toString p.1 ++ ":" ++ String.intercalate ";" (p.2.map fun s => s!"{s.pos},{s.len}")
    IO.println (file ++ "\t" ++ String.intercalate "|" (o.map fmt))
