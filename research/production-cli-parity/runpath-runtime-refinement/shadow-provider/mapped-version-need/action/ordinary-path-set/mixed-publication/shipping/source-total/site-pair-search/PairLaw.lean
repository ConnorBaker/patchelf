import Patchelf.Elf.MixedPathSpelling

open Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement
open Patchelf.Elf.MappedRequirements

private theorem choice_licensed (atSite : candidate ∈ pathChoices src text v s dyn nominal site base reads blocked)
    (found : Thunk.get candidate = some w) : Licensed src (base ++ w) reads := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp atSite
  simp [Thunk.get, guard, bind, Option.bind, pure] at found
  split at found <;> simp_all
  split at found <;> simp_all

private theorem join_frame (left : Licensed src (base ++ x) reads) (right : Licensed src (base ++ y) reads) :
    Licensed src (base ++ x ++ y) [] ↔ Licensed src (base ++ x ++ y) reads := by
  constructor
  · intro h
    refine ⟨h.1,fun s hs => ⟨(left.2 s hs).1,fun w hw => ?_⟩⟩
    rcases List.mem_append.mp hw with before | after
    · exact (left.2 s hs).2 _ before
    · exact (right.2 s hs).2 _ (List.mem_append_right _ after)
  · intro h
    exact ⟨h.1,by simp⟩

theorem pathPair_available (src text : ByteArray) (v : View) (s : Source)
    (dyn : Patchelf.Elf.ClassView.Section) (nominal : Span) (a b : MixedPathSite)
    (base : Words) (reads blocked : List Span) :
    let choices := fun role => pathChoices src text v s dyn nominal role base reads blocked
    (compatiblePair src base (choices a) (choices b)).isSome ↔
      ∃ l ∈ choices a, ∃ x, l.get = some x ∧ ∃ r ∈ choices b, ∃ y, r.get = some y ∧
        Licensed src (base ++ x ++ y) reads := by
  dsimp only
  simp [compatiblePair, Option.isSome_bind]
  apply exists_congr; intro l
  apply and_congr_right; intro hl
  cases el : l.get with
  | none => simp
  | some x =>
    simp
    apply exists_congr; intro r
    apply and_congr_right; intro hr
    cases er : r.get with
    | none => simp
    | some y =>
      simpa [apply_dite Option.isSome, List.append_assoc] using join_frame (choice_licensed hl el) (choice_licensed hr er)

#print axioms pathPair_available
