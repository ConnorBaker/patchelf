module
public import Reduced
import all Patchelf.Elf.StoredNeeded
@[expose] public section
open Patchelf Elf CLI ClassView StoredNeeded
namespace FieldAssignments

local instance : DecidableEq Span := fun x y => by cases x; cases y; infer_instance
deriving instance ReflBEq, LawfulBEq for Span
attribute [local instance] ClassView.byteArrayLawfulBEq

def Within (s : Span) (src : ByteArray) := s.pos+s.len ≤ src.size
def Holds (src out : ByteArray) (ws : Words) (reads : List Span) :=
  out.size = src.size ∧ (∀ w ∈ ws, Within w.1 src ∧ w.1.bytes out = w.2) ∧
    ∀ s ∈ reads, Within s src ∧ s.bytes out = s.bytes src

theorem split_iff (src out : ByteArray) (ws : Words) (reads : List Span) :
    Holds src out (split src ws reads).1 (split src ws reads).2 ↔ Holds src out ws reads := by
  simp only [Holds,split,List.partition_eq_filter_filter,List.mem_eraseDups,List.mem_filter,
    List.mem_append,List.mem_map,forall_and,Prod.exists,Prod.forall,
    beq_iff_eq]
  grind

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

theorem compatible (src : ByteArray) (ws : Words) (rs : List Span) :
    Licensed src ws rs ↔ ∃ out, Holds src out ws rs :=
  ⟨fun h => ⟨_,holds_emit h⟩, fun ⟨_,h⟩ => license_of_holds h⟩

theorem split_license (src : ByteArray) (ws : Words) (rs : List Span) :
    Licensed src (split src ws rs).1 (split src ws rs).2 ↔ Licensed src ws rs := by
  simp only [compatible,split_iff]

theorem split_emit (h : Licensed src ws rs) :
    emit src (split src ws rs).1 = emit src ws := by
  let small := (split src ws rs).1
  have complete := (split_iff ..).mp (holds_emit ((split_license ..).mpr h))
  apply ByteArray.ext_getElem (by simp)
  intro i hs hd
  have inside : i < src.size := by simpa using hd
  rw [StoredNeeded.at_emit inside (ws := ws)]
  cases hv : assigned ws i with
  | some b =>
    obtain ⟨w,m,hb⟩ := List.exists_of_findSome?_eq_some hv
    exact (getElem?_eq_some_iff.mp (found complete m hb)).2
  | none =>
    have smallNone : assigned small i = none := by
      apply List.findSome?_eq_none_iff.mpr
      intro w m
      apply List.findSome?_eq_none_iff.mp hv w
      simp [small,split,List.partition_eq_filter_filter,List.mem_eraseDups] at m
      exact m.1
    rw [StoredNeeded.at_emit inside,smallNone]

end FieldAssignments
