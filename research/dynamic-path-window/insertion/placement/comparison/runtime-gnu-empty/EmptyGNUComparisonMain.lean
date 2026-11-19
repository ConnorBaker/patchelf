import EmptyGNUComparison
open ElfDenotation

/-- Diagnostic for isolating full-width refusal even when every preceding stage succeeds. -/
def geometry (src : Growth.Buffer) : Except String Nat := do
  let image ← SharedDocument.decode src
  let table ← SelectedSymbols.select src image
  let some (_,h) ← SelectedHash.readGNUHeader src image | throw "missing GNU header"
  let geo ← (SelectedHash.gnuGeometry table.count src.size image h).mapError ("gnuGeometry: " ++ ·)
  return geo.chainCount

def main (args : List String) : IO Unit := do
  let command :: [path] := args | throw (IO.userError "compare|geometry INPUT")
  let src := Growth.Buffer.ofByteArray (← IO.FS.readBinFile path)
  match command with
  | "compare" =>
    let result ← IO.ofExcept (RuntimeEmptyGNU.compare src)
    IO.println s!"all-query agreement; captured symbols={result.val.symbols.length}"
  | "geometry" => IO.println s!"full-reader chain words={← IO.ofExcept (geometry src)}"
  | _ => throw (IO.userError "unknown comparison command")
