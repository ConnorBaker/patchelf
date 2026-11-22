module
import all Patchelf.Elf.SourceInsertion.RowDecoder
public import Patchelf.Elf.SourceInsertion.RowDecoder
@[expose] public section
open Patchelf Elf ClassView
namespace StoredMapped

/-- An actual first-NULL scan may resolve each active record independently. -/
theorem scanRows (v : View) (b : ByteArray) (ls : List LoadPages) (d : Span)
    (miss : v.runtimeOrigin (some ls) b d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size)=.error why)
    (rows : Array (Nat × Nat)) (room : rows.size < d.len/v.format.dynamic.size)
    (next : ∀ i : Fin rows.size, ∃ cell, v.runtimeBytes (some ls) b (d.pos+i.val*v.format.dynamic.size) v.format.dynamic.size=.ok cell ∧
      rows[i].1≠0 ∧ v.format.field cell v.format.dynamic 0 .tag=rows[i].1 ∧
      v.format.field cell v.format.dynamic 0 .value=rows[i].2)
    (stop : ∃ cell, v.runtimeBytes (some ls) b (d.pos+rows.size*v.format.dynamic.size) v.format.dynamic.size=.ok cell ∧
      v.format.field cell v.format.dynamic 0 .tag=0) :
    v.activeRuntimeRows b d.pos d.len (some ls)=.ok rows := by
  unfold View.activeRuntimeRows
  simp only [miss]
  let states : Nat → MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat)) := fun i => ⟨none,rows.extract 0 i⟩
  let done : MProd (Option (Array (Nat × Nat))) (Array (Nat × Nat)) := ⟨some rows,rows⟩
  have go (loop : Nat → _ → Except String (ForInStep _))
      (next : ∀ i < rows.size, loop i (states i) = .ok (.yield (states (i+1))))
      (last : loop rows.size (states rows.size) = .ok (.done done)) :
      forIn [:d.len/v.format.dynamic.size] ⟨none,#[]⟩ loop = .ok done := by
    simpa only [states,Array.extract_empty_of_stop_le_start (by omega : 0≤0)] using
      CompactProof.scanUntil _ _ room states done loop next last
  rw [go]
  · rfl
  · intro i hi
    obtain ⟨cell,read,nz,k,x⟩ := next ⟨i,hi⟩
    simp only [states,read,bind,Except.bind,k,x,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,if_false]
    rw [Array.extract_succ_right (by omega) hi]
    rfl
  · obtain ⟨cell,read,k⟩ := stop
    simp [states,done,read,k,bind,Except.bind]; rfl

end StoredMapped
