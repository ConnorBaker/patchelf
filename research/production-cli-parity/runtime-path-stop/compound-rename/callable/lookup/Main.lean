import CallableLookup
import Lean.Data.Json
open CallableLookup Lean

def main (args : List String) : IO Unit := do
  let [left, right] := args | throw <| IO.userError "expected SOURCE TARGET"
  let a ← IO.ofExcept (capture (← IO.FS.readBinFile left))
  let b ← IO.ofExcept (capture (← IO.FS.readBinFile right))
  let describe := fun (t : One) => Json.mkObj [
    ("name", toJson (String.fromUTF8? t.name)), ("st_value", toJson t.value),
    ("hits", Json.mkObj <| ["path","changed","stub","pbSh","pauG","pati","missing"].map
      fun q => (q, toJson (t.lookup q.toUTF8)))]
  IO.println <| (Json.mkObj [("before", describe a), ("after", describe b),
    ("all_queries", toJson (equivalent a b))]).compress
