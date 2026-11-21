import Patchelf.Elf.MappedPathSet
open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Overlap
abbrev Agrees (src word : ByteArray) (pos : Nat) (s : Span) :=
  ∀ j : Fin word.size, s.pos ≤ pos+j → pos+j < s.pos+s.len → src[pos+j]? = some word[j.val]

def decideAt (src word : ByteArray) (pos : Nat) (s : Span) : Decidable (Agrees src word pos s) := by
  let lo := s.pos-pos
  let hi := min word.size (s.pos+s.len-pos)
  let overlap := ∀ i : Fin (hi-lo), src[pos+(lo+i)]? = word[lo+i]?
  apply decidable_of_iff overlap
  constructor
  · intro agree j left right
    have i : j.val-lo < hi-lo := by dsimp [hi, lo]; omega
    have index : lo + (j.val-lo) = j.val := by dsimp [lo]; omega
    simpa only [index, getElem?_pos word j.val j.isLt] using agree ⟨_,i⟩
  · intro agree i
    have bound := i.isLt
    dsimp [hi,lo] at bound
    have fit : lo+i.val < word.size := by dsimp [lo]; omega
    rw [getElem?_pos word _ fit]
    exact agree ⟨_,fit⟩ (by dsimp [lo]; omega) (by dsimp [lo]; omega)

def license (src : ByteArray) (ws : Words) (reads : List Span) : Decidable (Licensed src ws reads) := by
  unfold Licensed
  letI (s : Span) (w : Span × ByteArray) : Decidable (Agrees src w.2 w.1.pos s) := decideAt ..
  infer_instance

def write (src : ByteArray) (ws : Words) (reads : List Span) : Except String ByteArray := by
  letI := license src ws reads
  exact if Licensed src ws reads then .ok (emit src ws) else .error "dynamic compaction conflicts with an elected source read"

theorem write_eq : write = DynamicRows.write := by
  funext src ws reads
  by_cases h : Licensed src ws reads <;> simp only [write,DynamicRows.write,h,if_true,if_false] <;> rfl

end Overlap
