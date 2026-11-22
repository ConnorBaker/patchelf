import EncodedCut
import Patchelf.CLI.Flags

open Patchelf Elf ClassView Encoder Writer
namespace OriginalField

/-- Original initialized object reads intersect the DYNAMIC table only in the value field of row j. -/
def confined (reads : List Span) (j : Nat) : Bool :=
  reads.all fun r => j*16+8 ≤ r.pos && r.pos+r.len ≤ j*16+16

def agrees (src : ByteArray) (area : Span) (rs : List Span) (keep : Array DynEntry) (row : DynEntry) (cut : Nat) :=
  rs.all fun r => (List.range r.len).all fun n =>
    let p := r.pos+n
    ((CutRead.atCut (keep.map DynEntry.write) row.write cut (p / 16)).bind (·[p%16]?)) == src[area.pos+p]?

theorem value_lane (row : DynEntry) (n : Nat) (small : n<8) :
    row.write[8+n]? = (writeU64 row.value)[n]? := by
  have hi : 8+n < row.write.size := by rw [DynEntry.write_size]; omega
  rw [getElem?_pos row.write _ hi, getElem?_pos (writeU64 row.value) n (show n < (writeU64 row.value).size by simpa using small)]
  unfold DynEntry.write
  rw [ByteArray.getElem_append_right (by simp)]
  simp

theorem old_lane (src : ByteArray) (start : Nat) (value : UInt64)
    (word : src.extract start (start+8) = writeU64 value) {n : Nat} (h : n<8) :
    src[start+n]? = (writeU64 value)[n]? := by
  have bound : n < (src.extract start (start+8)).size := by rw [word]; simpa using h
  have atLane := congrArg (fun b : ByteArray => b[n]?) word
  dsimp only at atLane
  rw [getElem?_pos (src.extract start (start+8)) n bound, ByteArray.getElem_extract bound] at atLane
  rw [getElem?_pos src (start+n) (ByteArray.getElem_extract_aux bound)]; exact atLane

/-- Every enrolled byte in the old size field is preserved when a fresh path uses that size as its index. -/
theorem frees (src : ByteArray) (area : Span) (rs : List Span) (j : Nat) (keep : Array DynEntry)
    (tag : DynTag) (pool : Nat) (bounds : confined rs j = true)
    (sizeField : src.extract (area.pos+(j*16+8)) (area.pos+(j*16+8)+8) = writeU64 pool.toUInt64) :
    agrees src area rs keep ⟨tag,pool.toUInt64⟩ j = true := by
  refine List.all_eq_true.mpr fun r mem => List.all_eq_true.mpr fun n hin => ?_
  have br := List.all_eq_true.mp bounds r mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at br
  have hn := List.mem_range.mp hin
  let p := r.pos+n
  have range : j*16+8 ≤ p ∧ p < j*16+16 := by dsimp [p];omega
  let lane := p-(j*16+8)
  have small : lane<8 := by dsimp [lane];omega
  have jpos : p/16=j := by omega
  have modpos : p%16=8+lane := by dsimp [lane]; omega
  have loc : area.pos+p=(area.pos+(j*16+8))+lane := by dsimp [lane];omega
  change (((CutRead.atCut _ _ j (p/16)).bind (·[p%16]?)) == src[area.pos+p]?)=true
  rw [jpos, modpos,loc,old_lane src _ _ sizeField small]
  simp [CutRead.atCut,value_lane _ _ small]

/-- The source proof supplies a witness for the actual bounded first-hit scan. -/
theorem found (src : ByteArray) (area : Span) (rs : List Span) (keep : Array DynEntry) (tag : DynTag)
    (j pool : Nat) (legal : j < keep.size) (bounds : confined rs j)
    (field : src.extract (area.pos+(j*16+8)) (area.pos+(j*16+8)+8) = writeU64 pool.toUInt64) :
    ((List.range keep.size).find? (agrees src area rs keep ⟨tag,pool.toUInt64⟩)).isSome := by
  exact List.find?_isSome.mpr ⟨j,List.mem_range.mpr legal,frees _ _ _ _ _ _ _ bounds field⟩

end OriginalField
