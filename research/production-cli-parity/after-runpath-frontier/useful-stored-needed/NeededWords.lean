import NeededFootprint

namespace Patchelf.Research.NeededFootprint
open Elf ClassView

abbrev Words := List (Span × ByteArray)

/-- The first assignment at this byte controls it. Source licensing checks every consumer. -/
def assigned (ws : Words) (i : Nat) : Option UInt8 :=
  ws.findSome? fun (s,b) => if s.pos ≤ i then b[i-s.pos]? else none

def emit (src : ByteArray) (ws : Words) : ByteArray :=
  ⟨Array.ofFn fun i : Fin src.size => (assigned ws i).getD src[i.val]⟩

@[simp] theorem emit_size : (emit src ws).size = src.size := by
  exact Array.size_ofFn

private theorem at_emit {i : Nat} (h : i < src.size) :
    (emit src ws)[i]'(by simpa using h) = (assigned ws i).getD src[i] := by
  change (Array.ofFn _)[i]'(by simpa only [Array.size_ofFn] using h) = _
  simp

/-- Finite source equations on the proposed code bytes and the original read footprint. -/
def Licensed (src : ByteArray) (ws : Words) (reads : List Span) : Prop :=
  (∀ w ∈ ws, w.1.pos+w.1.len ≤ src.size ∧ w.1.len = w.2.size ∧
    ∀ j : Fin w.2.size, assigned ws (w.1.pos+j) = some w.2[j.val]) ∧
  (∀ s ∈ reads, s.pos+s.len ≤ src.size ∧
    ∀ w ∈ ws, ∀ j : Fin w.2.size, s.pos ≤ w.1.pos+j → w.1.pos+j < s.pos+s.len →
      src[w.1.pos+j]? = some w.2[j.val])

instance (src : ByteArray) (ws : Words) (reads : List Span) : Decidable (Licensed src ws reads) := by
  unfold Licensed; infer_instance

theorem emit_word (h : Licensed src ws reads) (hw : (s,b) ∈ ws) : s.bytes (emit src ws) = b := by
  obtain ⟨fit,len,codes⟩ := h.1 (s,b) hw
  dsimp only at fit len codes
  unfold Span.bytes
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract,emit_size,Nat.min_eq_left fit]
    omega
  · intro i hi hb
    have valid : s.pos+i < src.size := by omega
    rw [ByteArray.getElem_extract, at_emit valid, codes ⟨i,hb⟩]
    rfl

theorem emit_read (h : Licensed src ws reads) (hs : s ∈ reads) : s.bytes (emit src ws) = s.bytes src := by
  obtain ⟨fit,bytes⟩ := h.2 s hs
  apply (ByteArray.extract_eq_extract_iff_getElem (by simpa using fit) fit).2
  intro i hi
  have inside : s.pos+i < src.size := by omega
  rw [at_emit inside]
  cases hval : assigned ws (s.pos+i) with
  | none => rfl
  | some v =>
    obtain ⟨⟨w,b⟩,hw,hb⟩ := List.exists_of_findSome?_eq_some hval
    dsimp only at hb
    split at hb
    next le =>
      obtain ⟨hj,rfl⟩ := getElem?_eq_some_iff.mp hb
      have loc : w.pos+(s.pos+i-w.pos) = s.pos+i := by omega
      have same := bytes (w,b) hw ⟨s.pos+i-w.pos,hj⟩ (by dsimp; omega) (by dsimp; omega)
      simpa only [loc, getElem?_pos src (s.pos+i) inside,Option.some.injEq] using same.symm
    next => contradiction

end Patchelf.Research.NeededFootprint
