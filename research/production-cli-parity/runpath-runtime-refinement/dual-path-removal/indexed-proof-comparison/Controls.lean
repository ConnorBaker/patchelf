module
import all Indexed
import all Patchelf.Elf.ClassDynamicRows
import all Patchelf.Elf.StoredNeeded
import all Patchelf.Elf.ClassView
import all Patchelf.Elf.ClassPlacement
open Patchelf.Elf Patchelf.Elf.ClassView
namespace IndexedControls
private def fill (f : Format) (rows : Array (Nat × Nat)) : Except String ByteArray := do
 let mut src : ByteArray := ⟨Array.replicate 256 0⟩
 for ((tag,value),i) in rows.zipIdx do
  src ← f.put src f.dynamic (64+i*f.dynamic.size) .tag tag
  src ← f.put src f.dynamic (64+i*f.dynamic.size) .value value
 src ← f.put src f.dynamic (64+rows.size*f.dynamic.size) .value 37
 return src
private def cases : Array (Array (Nat × Nat)) := #[
 #[(1,7),(14,5)], #[(29,11),(1,7),(1,7),(14,5)],
 #[(1,7),(15,11),(14,5),(29,13),(66,17)], #[(1,7),(29,11)],
 #[(15,11),(29,13)], #[(29,11),(0x70000035,52)]]
private def runCase (f : Format) (rows : Array (Nat × Nat)) : Except String (Bool × Bool × Bool) := do
 let src ← fill f rows
 let table : DynamicRows.Table := ⟨⟨64,(rows.size+1)*f.dynamic.size⟩,rows⟩
 let sourceRows ← f.rows src table.span
 let old ← DynamicRows.assignments src f table
 let fresh ← IndexedRemoval.assignments src f table
 let out := StoredNeeded.emit src old
 let decoded ← f.rows out table.span
 let kept := rows.filter DynamicRows.retained
 let mips := rows.any (fun r => r.1 == 0x70000035)
 return (sourceRows == rows && old == fresh,decide (StoredNeeded.Licensed src old []) &&
   decide (StoredNeeded.Licensed src (old++old) []),
   if mips then decoded != kept && f.field out f.dynamic 64 .value == 52+f.dynamic.size else decoded == kept)
private def conflict : Except String Bool := do
 let f : Format := ⟨false,false⟩
 let rows := #[(29,11),(1,7),(14,5)]
 let src ← fill f rows
 let first : DynamicRows.Table := ⟨⟨64,32⟩,rows⟩
 let second : DynamicRows.Table := ⟨⟨72,24⟩,#[(1,7),(14,5)]⟩
 let a ← DynamicRows.assignments src f first
 let b ← DynamicRows.assignments src f second
 return !(decide (StoredNeeded.Licensed src (a++b) []))
private def terminalAlias : Except String Bool := do
 let f : Format := ⟨false,false⟩
 let src ← fill f #[(1,7),(29,37)]
 let table : DynamicRows.Table := ⟨⟨64,24⟩,#[(1,7),(29,37)]⟩
 let words ← DynamicRows.assignments src f table
 let canonical := words.map fun (span,bytes) =>
   (span,if span.pos == 72 then ByteArray.mk (Array.replicate span.len 0) else bytes)
 return decide (StoredNeeded.Licensed src words [⟨76,4⟩]) &&
   !(decide (StoredNeeded.Licensed src canonical [⟨76,4⟩])) &&
   f.field (StoredNeeded.emit src words) f.dynamic 72 .value == 37
end IndexedControls
public def main : IO Unit := do
 let mut count := 0
 for wide in [false,true] do
  for msb in [false,true] do
   for rows in IndexedControls.cases do
    let .ok (same,license,read) := IndexedControls.runCase ⟨wide,msb⟩ rows | throw (IO.userError "source/reader")
    unless same && license && read do throw (IO.userError s!"comparison {count}")
    count := count+1
 IO.println s!"{count} exact assignment/NULL/tail/equal-overlap/decoded-order controls PASS"
 unless IndexedControls.conflict.toOption == some true do throw (IO.userError "conflicting aliases")
 unless IndexedControls.terminalAlias.toOption == some true do throw (IO.userError "terminal alias")
 IO.println "distinct-origin conflicting copies refuse; MIPS raw stable-filter and NULL alias counters PASS"

-- The actual NULL value is observable through an equal-value source alias.
