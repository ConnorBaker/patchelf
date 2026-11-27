import IndependentNote
import OccurrenceErase

namespace IndependentNote
open Editor Editor.Header Editor.ResolutionNote
open private originAt from Editor.ResolutionView
open private byte from IndependentNote

private theorem atOrigin (h : memoryOrigin size ps p page = some a) :
    a.len = p.extent ∧ a.stop ≤ size := by
  unfold memoryOrigin originAt at h
  simp only [bind,Option.bind,guard,pure] at h
  split at h <;> simp_all
  split at h <;> simp_all
  rename_i pos found
  obtain ⟨l,_,selected⟩ := Array.exists_of_findSome?_eq_some found
  subst a
  split at selected <;> simp_all [Area.stop]

private theorem foldSize (indices : List Nat) (b : ByteArray) (get : Nat → Option UInt8)
    (h : (forIn indices b (fun i acc => do return .yield (acc.push (← get i)))) = some output) :
    output.size = b.size+indices.length := by
  induction indices generalizing b with
  | nil => simpa using congrArg (Option.map ByteArray.size) h.symm
  | cons i is ih =>
    cases val : get i with
    | none => simp [List.forIn_cons,val] at h
    | some u =>
      apply (ih (b.push u) (by simpa [List.forIn_cons,val] using h)).trans
      simp [Nat.add_assoc,Nat.add_comm 1]

theorem memory_size (h : memory src ps p page = some b) : b.size = p.extent := by
  cases pos : memoryOrigin src.size ps p page with
  | some a =>
    cases Option.some.inj (h.symm.trans (from_origin pos))
    obtain ⟨width,bound⟩ := atOrigin pos
    rw [Area.bytes,ByteArray.size_extract,Nat.min_eq_left bound]
    simp [Area.stop,width]
  | none =>
    unfold memory at h
    simp only [pos,Std.Legacy.Range.forIn_eq_forIn_range'] at h
    by_cases c : compatible ps page
    · simp only [c,guard,ite_true,pure,bind,Option.bind_some] at h
      have size := foldSize (List.range' 0 [:p.extent].size) ByteArray.empty
        (fun i => byte src ps page (p.va+i)) (by simpa using h)
      simpa [Std.Legacy.Range.size] using size
    · simp [c,guard,failure] at h

/-- The nominal answer supplies its file width. Only the present virtual
    worlds share the memory width. An absent world contributes no equation. -/
def widths? (previous : Nat) (nominal : ByteArray) (pages : List (Option ByteArray)) :=
  (OccurrenceErase.width? previous 0 (pages.reduceOption.map ByteArray.size)).map (nominal.size,·)

theorem widths_possible :
    (widths? previous nominal pages).isSome ↔ ∃ m, ∀ b ∈ pages.reduceOption, b.size = m := by
  simp [widths?,OccurrenceErase.width_iff]

theorem widths_when (agree : ∀ b ∈ pages.reduceOption, b.size = w)
    (fallback : pages.reduceOption = [] → previous = w) :
    widths? previous nominal pages = some (nominal.size,w) := by
  cases e : pages.reduceOption with
  | nil => simp [widths?,e,OccurrenceErase.width?,fallback e]
  | cons b bs =>
    simp only [e,List.mem_cons] at agree
    have h := agree b (.inl rfl)
    have t : ∀ k ∈ bs, k.size = w := fun k m => agree k (.inr m)
    simp [widths?,e,OccurrenceErase.width?,h]
    exact t

/-- Inverting the observed nominal and virtual bytes recovers their independent
    effective widths for every ELF row, including memory read via the byte fallback. -/
theorem widths_of_readings (src : ByteArray) (ps : Array Entry) (p : Entry) :
    widths? p.extent (p.file.bytes src) (pageSizes.map (memory src ps p)) =
      some ((p.file.bytes src).size,p.extent) := by
  apply widths_when (fallback := fun _ => rfl)
  intro b m
  simp only [List.reduceOption,List.mem_filterMap,List.mem_map] at m
  obtain ⟨_,⟨q,_,rfl⟩,h⟩ := m
  exact memory_size h

end IndependentNote
