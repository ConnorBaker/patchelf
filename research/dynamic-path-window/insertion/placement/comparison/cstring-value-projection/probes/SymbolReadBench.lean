import CStringFusedReader
import QualifyInsertion
open ElfDenotation Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument NameOnly.RuntimeCore
private def printNow (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush
private def force (r : Except String α) : IO α := match r with
  | .ok x => pure x
  | .error e => throw (IO.userError e)
private def mix (h : UInt64) (v : Nat) : UInt64 := (h ^^^ v.toUInt64) * 1099511628211
private def fingerprint (cells : List SymbolObservation.Cell) : UInt64 :=
  cells.foldl (fun h c =>
    let h := mix h c.nameIndex.toNat
    let h := c.text.val.foldl (fun h b => mix h b.toNat) (mix h c.text.val.length)
    (List.finRange 20).foldl (fun h i => mix h (c.rest i).toNat) h) 1469598103934665603

def main (args : List String) : IO Unit := do
  let [input,mode,limit] := args | throw (IO.userError "INPUT original|fused COUNT(0=all)")
  let source := Buffer.ofByteArray (← IO.FS.readBinFile input)
  let image ← force (SharedDocument.decode source)
  let table ← force (SelectedSymbols.select source image)
  let count := if limit.toNat! == 0 then table.count else min limit.toNat! table.count
  printNow s!"BEGIN mode={mode} requested={count} actualCount={table.count} pool={image.dynamic.pool.size}"
  let t ← IO.monoMsNow
  let cells ← force (if mode == "fused" then readCellsFused source image.order image.dynamic.pool.offset
    image.dynamic.pool.size table.offset count else SymbolObservation.readCells source image.order
      image.dynamic.pool.offset image.dynamic.pool.size table.offset count)
  let elapsed := (← IO.monoMsNow)-t
  printNow s!"END ms={elapsed} cells={cells.length} fingerprint={fingerprint cells}"
