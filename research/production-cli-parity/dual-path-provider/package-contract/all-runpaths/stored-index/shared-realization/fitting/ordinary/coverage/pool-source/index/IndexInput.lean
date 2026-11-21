import IndexSchedule
import IndexByte
open Patchelf Elf ClassView StoredNeeded
namespace PoolIndex

def window (src : ByteArray) (ws : Words) (s : Span) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (min s.len (src.size-s.pos)) => (byte src ws (s.pos+i)).getD 0⟩

theorem window_image (src : ByteArray) (ws : Words) (s : Span) :
    window src ws s=s.bytes (emit src ws) := by
  apply ByteArray.ext_getElem
  · change (Array.ofFn _).size = _; rw [Array.size_ofFn,Span.bytes,ByteArray.size_extract,emit_size]; omega
  · intro i hi hj
    change (Array.ofFn _)[i] = _
    rw [Array.getElem_ofFn,byte_image]
    change _ = ((emit src ws).extract s.pos (s.pos+s.len))[i]
    rw [ByteArray.getElem_extract]
    have h : s.pos+i < (emit src ws).size := by
      simp [Span.bytes,ByteArray.size_extract] at hj
      simp; omega
    simp only [getElem?_pos (emit src ws) (s.pos+i) h,Option.getD_some]

def sparseInput (src : ByteArray) (ws : Words) : Input :=
  ⟨fun v ls => v.runtimeOrigin (some ls) src,window src ws,
   fun f s => f.read (window src ws s) 0 s.len⟩

theorem sparse_eq (src : ByteArray) (ws : Words) :
    sparseInput src ws = actualInput (emit src ws) := by
  unfold sparseInput actualInput
  congr 1
  · funext v ls a n
    simp only [View.runtimeOrigin,emit_size]
    split <;> rfl
  · exact funext (window_image src ws)
  · funext f s
    rw [window_image]
    apply f.read_congr_at
    intro i hi
    by_cases h : s.pos+i < (emit src ws).size
    · have fit : i < (s.bytes (emit src ws)).size := by
        simp only [Span.bytes,ByteArray.size_extract]; omega
      rw [Nat.zero_add,getElem?_pos (s.bytes (emit src ws)) i fit,getElem?_pos (emit src ws) (s.pos+i) h]; exact congrArg some (ByteArray.getElem_extract ..)
    · have no : ¬i < (s.bytes (emit src ws)).size := by
        simp only [Span.bytes,ByteArray.size_extract]; omega
      simp only [Nat.zero_add,getElem?_neg (emit src ws) (s.pos+i) h,getElem?_neg (s.bytes (emit src ws)) i no]

/-- Every first-stage replacement intersecting a stage-two read and write must
have the proposed byte; unwritten intersections retain their original byte. -/
def LicensedAfter (src : ByteArray) (first second : Words) (reads : List Span) : Prop :=
  (∀ w ∈ second, w.1.pos+w.1.len ≤ src.size ∧ w.1.len=w.2.size ∧
    ∀ j : Fin w.2.size, assigned second (w.1.pos+j)=some w.2[j.val]) ∧
  (∀ s ∈ reads, s.pos+s.len ≤ src.size ∧
    ∀ w ∈ second, ∀ j : Fin w.2.size, s.pos ≤ w.1.pos+j → w.1.pos+j < s.pos+s.len →
      byte src first (w.1.pos+j)=some w.2[j.val])

instance : Decidable (LicensedAfter src first second reads) := by
  unfold LicensedAfter
  letI (s : Span) (w : Span × ByteArray) : Decidable (∀ j : Fin w.2.size,
      s.pos ≤ w.1.pos+j → w.1.pos+j < s.pos+s.len →
      byte src first (w.1.pos+j)=some w.2[j.val]) :=
    if h : w.1.pos+w.2.size ≤ s.pos ∨ s.pos+s.len ≤ w.1.pos then
      isTrue fun j lo hi => by have := j.isLt; omega
    else inferInstance
  infer_instance

theorem license_eq : LicensedAfter src first second reads ↔ Licensed (emit src first) second reads := by
  simp only [LicensedAfter,Licensed,emit_size,byte_image]
end PoolIndex
