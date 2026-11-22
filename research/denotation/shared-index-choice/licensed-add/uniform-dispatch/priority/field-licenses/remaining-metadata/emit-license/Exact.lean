module
public import Patchelf.Elf.BootstrapPrefix
import all Std.Data.ByteSlice
@[expose] public section
open Patchelf Elf ClassView StoredNeeded
namespace FieldAssignments
attribute [local instance] ClassView.byteArrayLawfulBEq

def Within (s : Span) (src : ByteArray) := s.pos+s.len ≤ src.size
def Holds (src out : ByteArray) (ws : Words) (reads : List Span) :=
  out.size = src.size ∧ (∀ w ∈ ws, Within w.1 src ∧ w.1.bytes out = w.2) ∧
    ∀ s ∈ reads, Within s src ∧ s.bytes out = s.bytes src

theorem holds_emit (h : Licensed src ws reads) : Holds src (emit src ws) ws reads :=
  ⟨emit_size,fun w hw => ⟨(h.1 w hw).1,emit_word h hw⟩,fun s hs => ⟨(h.2 s hs).1,emit_read h hs⟩⟩

private theorem byteOf {s : Span} {out b : ByteArray} (w : s.bytes out = b) (j : Fin b.size) :
    out[s.pos+j.val]? = some b[j.val] := by
  subst b
  rw [getElem?_pos out _ (ByteArray.getElem_extract_aux j.isLt)]
  exact congrArg some (ByteArray.getElem_extract j.isLt).symm

private def cell (w : Span × ByteArray) (i : Nat) :=
  if w.1.pos ≤ i then w.2[i-w.1.pos]? else none

private theorem found (h : Holds src out ws rs) (m : w ∈ ws) (v : cell w i = some x) :
    out[i]? = some x := by
  unfold cell at v
  split at v
  · rename_i le
    obtain ⟨bound,rfl⟩ := getElem?_eq_some_iff.mp v
    simpa [Nat.add_sub_of_le le] using (byteOf (h.2.1 w m).2 ⟨i-w.1.pos,bound⟩)
  · contradiction

theorem license_of_holds (h : Holds src out ws rs) : Licensed src ws rs := by
  constructor
  · intro w wm
    obtain ⟨bound,content⟩ := h.2.1 w wm
    have sized := congrArg ByteArray.size content
    simp only [Span.bytes,ByteArray.size_extract,h.1,Nat.min_eq_left bound] at sized
    refine ⟨bound,by omega,?_⟩
    intro j
    have here : cell w (w.1.pos+j) = some w.2[j.val] := by simp [cell]
    change List.findSome? (fun t => cell t (w.1.pos+j)) ws = _
    cases hv : ws.findSome? (fun t => cell t (w.1.pos+j)) with
    | none => exact False.elim (by simpa [here] using List.findSome?_eq_none_iff.mp hv w wm)
    | some v =>
      obtain ⟨t,tm,tv⟩ := List.exists_of_findSome?_eq_some hv
      exact (found h tm tv).symm.trans (found h wm here)
  · intro s sm
    obtain ⟨bound,content⟩ := h.2.2 s sm
    refine ⟨bound,?_⟩
    intro w wm j lo hi
    let i := w.1.pos+j.val
    have here := byteOf (h.2.1 w wm).2 j
    have foot : i-s.pos < (s.bytes src).size := by
      simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left bound]; dsimp [i]; omega
    have source := byteOf (out := src) (s := s) rfl ⟨i-s.pos,foot⟩
    have target := byteOf content ⟨i-s.pos,foot⟩
    have coord : s.pos+(i-s.pos)=i := Nat.add_sub_of_le lo
    rw [coord] at source target
    exact (source.trans target.symm).trans here

theorem licensedSpans_eq (src : ByteArray) (ws : Words) (reads : List Span) :
    BootstrapPrefix.licensedSpans src ws reads = decide (Licensed src ws reads) := by
  apply Bool.eq_iff_iff.mpr
  have h : Licensed src ws reads ↔ Holds src (emit src ws) ws reads :=
    ⟨holds_emit,license_of_holds⟩
  simp [BootstrapPrefix.licensedSpans, h, Holds, Within, List.all_eq_true,
    ByteSlice.beq,ByteSlice.toByteArray,ByteSlice.ofByteArray,ByteSlice.size,ByteSlice.start,ByteSlice.stop,ByteSlice.byteArray,Prod.forall, beq_iff_eq]

end FieldAssignments
