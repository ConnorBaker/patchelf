import StagedStorage
import CandidateGrid
open Patchelf Elf CLI Encoder ClassView MappedPathSet StoredNeeded PoolSource OriginalField
private def run (src raw : ByteArray) : E (Nat × Moved.Image src × ByteArray) := do
  let pe ← (parse src).mapError parseErrorMessage
  let ⟨os,read⟩ ← marked (pathNameSource src)
  let ⟨s,hs⟩ ← stored os
  let e := pe.elf
  let ⟨rows,_⟩ ← stored e.dynamic
  let ⟨ds,_⟩ ← stored e.dynstr
  let sel := ShrinkPath.occurrences rows.zipIdx (·.1.tag.encodeU64.toNat) Prod.snd true
  let ⟨i,_⟩ ← stored sel.1
  let row : DynEntry := ⟨.runpath,ds.bytes.size.toUInt64⟩
  let rs ← (editPathRows src e ds rows i sel.2 raw row).mapError CliError.message
  let edited := dynamicTableImage e rs (some (ds.appendPathBytes raw).toTable)
  let l := layout e edited s
  let ⟨(d,area,idx,rr,path),_⟩ ← stored (table l i)
  let reads ← objectProtectionAt src s (pure [tail src e,area])
  let keep := rr.eraseIdxIfInBounds idx
  let acc := agrees src area (relativeReads area reads).eraseDups keep path
  let ⟨k,_⟩ ← stored (choose idx keep.size acc)
  let tree := cutImage l d rr idx k path acc
  let ⟨m,_⟩ ← DynamicStorage.staged src s (read.trans (congrArg Except.ok hs)) tree d reads
  let out ← finishBytes src e reads m.clean
  let real ← placedStringPool {} src e edited s (some i)
  if out != real then throw "different from selected product placement"
  return (k,m,out)

def main (args : List String) : IO Unit := do
  let [file,pre,post] := args | throw (IO.userError "FILE RAW-OUT PLACED-OUT")
  match run (← IO.FS.readBinFile file) "$ORIGIN/../lib/long-directory-name".toUTF8 with
  | .error e => IO.println s!"decline {e}"
  | .ok (k,m,out) =>
    if m.clean != emit m.base m.combinedWords then throw (IO.userError "schedule differs")
    IO.FS.writeBinFile pre m.clean
    IO.FS.writeBinFile post out
    IO.println s!"cut {k}, {m.combinedWords.length} bounded assignments, {m.clean.size} body, {out.size} placed"
