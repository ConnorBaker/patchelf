import ImportBinding
import Lean.Data.Json
open ImportBinding Lean Patchelf.Elf

def display (raw : Nat) (o : Observation) : Json :=
  let chosen := match o.binding with
    | .imported r => Json.mkObj [("provider", toJson (String.fromUTF8? r.provider)),
        ("version", toJson (String.fromUTF8? r.names.1)), ("hash", toJson r.hash),
        ("aux_hidden", toJson r.hidden)]
    | .exact code _ => Json.mkObj [("exact", toJson code)]
  Json.mkObj [("raw", toJson raw), ("name", toJson (String.fromUTF8? o.symbol.name)),
    ("info", toJson o.symbol.info), ("other", toJson o.symbol.other),
    ("shndx", toJson o.symbol.shndx), ("versym_high", toJson o.high), ("binding", chosen)]

def main (args : List String) : IO Unit := do
  let [left, right, ordinal] := args | throw <| IO.userError "SOURCE TARGET ORDINAL"
  let some i := ordinal.toNat? | throw <| IO.userError "expected decimal symbol ordinal"
  let a ← IO.ofExcept (observe (← IO.FS.readBinFile left) i)
  let b ← IO.ofExcept (observe (← IO.FS.readBinFile right) i)
  let project := fun (rows : List (Nat × List (Nat × Observation))) =>
    rows.map fun (page,rs) => (page,rs.map Prod.snd)
  let seen := fun (rows : List (Nat × List (Nat × Observation))) =>
    rows.map fun (page,rs) => (page,rs.map fun (raw,o) => display raw o)
  IO.println <| (Json.mkObj [("equal", toJson (project a == project b)),
    ("before", toJson (seen a)), ("after", toJson (seen b))]).compress
