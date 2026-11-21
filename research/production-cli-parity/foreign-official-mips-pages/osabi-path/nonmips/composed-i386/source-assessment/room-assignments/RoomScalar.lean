import RoomSelection
import AtEmit
open Patchelf Elf ClassView StoredNeeded Patchelf.Research.ClassWrites
@[expose] public section
namespace PoolAppend
def writtenBytes (f : Format) (width value : Nat) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin width => (value >>> (8*f.digit width i.val)).toUInt8)⟩
theorem field_assignment (f : Format) (src : ByteArray) (schema : Schema) (base : Nat)
    (slot : Slot) (value : Nat) (fit : Fits schema base src.size slot value) :
    let w := schema.locate slot base
    f.put src schema base slot value = .ok (emit src [(w,writtenBytes f w.len value)]) := by
  intro w
  obtain ⟨out,put,sz,_,digits,frame⟩ := scalar f src schema base slot value fit
  rw [put]
  apply congrArg Except.ok
  apply ByteArray.ext_getElem (sz.trans emit_size.symm)
  intro i ho he
  have hi : i<src.size := by omega
  rw [emittedAt _ _ i hi]
  simp only [assigned,List.findSome?_cons,List.findSome?_nil]
  have wsize : (writtenBytes f w.len value).size=w.len := Array.size_ofFn
  by_cases lo : w.pos≤i
  · rw [if_pos lo]
    by_cases k : i-w.pos<w.len
    · let j := f.digit w.len (i-w.pos)
      have hj : j<w.len := by dsimp [j,Format.digit];split <;> omega
      have inv : f.digit w.len j=i-w.pos := by dsimp [j,Format.digit];split <;> omega
      have b := digits j hj
      change out[w.pos+f.digit w.len j]?=_ at b
      rw [inv, Nat.add_sub_of_le lo,getElem?_pos out i ho] at b
      have b' := Option.some.inj b
      rw [getElem?_pos (writtenBytes f w.len value) _ (by rwa [wsize])]
      change out[i]=_
      apply b'.trans
      change _ = (Array.ofFn (fun q : Fin w.len => (value >>> (8*f.digit w.len q.val)).toUInt8))[i-w.pos]'(by simpa using k)
      rw [Array.getElem_ofFn]
    · have b := frame i (Or.inr (by change w.pos+w.len≤i;omega))
      rw [getElem?_pos out i ho,getElem?_pos src i hi] at b
      rw [getElem?_neg (writtenBytes f w.len value) _ (by rwa [wsize])]
      exact Option.some.inj b
  · rw [if_neg lo]
    have b := frame i (Or.inl (by change i<w.pos;omega))
    rw [getElem?_pos out i ho,getElem?_pos src i hi] at b
    exact Option.some.inj b
end PoolAppend
