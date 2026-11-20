import NeededFootprint

namespace Patchelf.Research.NeededFootprint
open Elf ClassView

abbrev Words := List (Span × ByteArray)

/-- The first assignment at this byte controls it. Source licensing checks every consumer. -/
def assigned (ws : Words) (i : Nat) : Option UInt8 :=
  ws.findSome? fun (s,b) => if s.pos ≤ i then b[i-s.pos]? else none

/-- Pointwise denotation, used for comparison and in the representation proof. -/
def reference (src : ByteArray) (ws : Words) : ByteArray :=
  ⟨Array.ofFn fun i : Fin src.size => (assigned ws i).getD src[i.val]⟩

@[simp] private theorem ref_size : (reference src ws).size = src.size := Array.size_ofFn
private theorem ref_at {i : Nat} (h : i < src.size) :
    (reference src ws)[i]'(by simpa using h) = (assigned ws i).getD src[i] := by
  change (Array.ofFn _)[i]'(by simpa only [Array.size_ofFn] using h) = _
  simp

private def oneCopy (dest : ByteArray) (pos : Nat) (b : ByteArray) : ByteArray :=
  b.copySlice 0 dest pos (min b.size (dest.size-pos))

private theorem parts (dest b : ByteArray) (pos : Nat) :
    oneCopy dest pos b = dest.extract 0 pos ++ b.extract 0 (min b.size (dest.size-pos)) ++
      dest.extract (pos+min b.size (dest.size-pos)) dest.size := by
  simp only [oneCopy,ByteArray.copySlice_eq_append,Nat.zero_add,Nat.sub_zero,ByteArray.size_data]
  rw [Nat.min_eq_left (Nat.min_le_left _ _)]

@[simp] private theorem one_size : (oneCopy dest pos b).size = dest.size := by
  rw [parts]
  simp only [ByteArray.size_append,ByteArray.size_extract,Nat.sub_zero]
  omega

private theorem one_at (h : i < dest.size) :
    (oneCopy dest pos b)[i]'(by simpa using h) =
      (if pos ≤ i then b[i-pos]? else none).getD dest[i] := by
  simp only [parts]
  have left : (dest.extract 0 pos).size = min pos dest.size := by simp
  have mid : (b.extract 0 (min b.size (dest.size-pos))).size = min b.size (dest.size-pos) := by
    simp only [ByteArray.size_extract,Nat.min_eq_left (Nat.min_le_left _ _),Nat.sub_zero]
  have pre := ByteArray.size_append (a:=dest.extract 0 pos) (b:=b.extract 0 (min b.size (dest.size-pos)))
  by_cases lo : i < pos
  · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_left (by omega),
      ByteArray.getElem_extract,if_neg (by omega)]
    simp
  · have start : min pos dest.size = pos := by omega
    rw [if_pos (by omega)]
    by_cases inside : i-pos < b.size
    · rw [ByteArray.getElem_append_left (by omega),ByteArray.getElem_append_right (by omega),
        ByteArray.getElem_extract,getElem?_pos b _ inside]
      simp [left,start]
    · rw [ByteArray.getElem_append_right (by omega),ByteArray.getElem_extract,getElem?_neg b _ inside]
      simp only [Option.getD_none]
      congr 1
      omega

/-- Reverse-order copies implement the first assignment at each byte. -/
def emit (src : ByteArray) (ws : Words) : ByteArray :=
  ws.foldr (fun (s,b) dest => oneCopy dest s.pos b) src

@[simp] theorem emit_size : (emit src ws).size = src.size := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa only [emit,List.foldr_cons,one_size] using ih

private theorem at_emit {i : Nat} (h : i < src.size) :
    (emit src ws)[i]'(by simpa using h) = (assigned ws i).getD src[i] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with ⟨s,b⟩
    change (oneCopy (emit src ws) s.pos b)[i]'(by simpa using h) = _
    rw [one_at (by simpa using h),ih]
    simp only [assigned,List.findSome?_cons]
    cases (if s.pos ≤ i then b[i-s.pos]? else none) <;> rfl

theorem emit_eq_reference (src : ByteArray) (ws : Words) : emit src ws = reference src ws := by
  apply ByteArray.ext_getElem (by simp)
  intro i h _
  have hi : i < src.size := by simpa using h
  rw [at_emit hi,ref_at hi]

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
