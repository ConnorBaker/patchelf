import ElfFoundation
import Mathlib.Data.List.Forall2

namespace ElfDenotation.Growth

theorem list_filter_singleton_index (items : List α) (predicate : α → Bool)
    (i : Fin items.length) (selected : predicate items[i] = true)
    (others : ∀ j : Fin items.length, j ≠ i → predicate items[j] = false) :
    items.filter predicate = [items[i]] := by
  induction items with
  | nil => exact Fin.elim0 i
  | cons head tail ih =>
    cases i using Fin.cases with
    | zero =>
      have empty : tail.filter predicate = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro item member
        obtain ⟨j,inside,same⟩ := List.getElem_of_mem member
        have other := others ⟨j+1,by simp; omega⟩ (by simp)
        simpa [same] using other
      change predicate head = true at selected
      simp [selected,empty] 
    | succ i =>
      have noHead := others 0 (by intro same; have := congrArg Fin.val same; simp at this)
      change predicate head = false at noHead
      have tailSelected : predicate tail[i] = true := selected
      have tailOthers : ∀ j : Fin tail.length, j ≠ i → predicate tail[j] = false := by
        intro j different
        exact others j.succ (by simpa using different)
      simpa [List.filter_cons,noHead] using ih i tailSelected tailOthers

def mappedCandidate (address width : Nat) (segment : Segment) : Bool :=
  segment.kind == 1 && segment.virtualAddress ≤ address &&
    address+width ≤ segment.virtualAddress+segment.fileSize

theorem mapped_singleton (segments : Array Segment) (address width : Nat)
    (i : Fin segments.size) (selected : mappedCandidate address width segments[i] = true)
    (others : ∀ j : Fin segments.size, j ≠ i → mappedCandidate address width segments[j] = false) :
    mapped segments address width =
      .ok (segments[i].fileOffset+(address-segments[i].virtualAddress)) := by
  have filtered : segments.filter (mappedCandidate address width) = #[segments[i]] := by
    apply Array.toList_inj.mp
    simpa using list_filter_singleton_index segments.toList (mappedCandidate address width)
      ⟨i.val,by simp⟩ selected (by intro j different; exact others ⟨j.val,by simp⟩ (by simpa using different))
  unfold mapped
  change (do
    let candidates := segments.filter (mappedCandidate address width)
    require (candidates.size == 1) "virtual range has no unique file-backed LOAD mapping"
    let segment := candidates[0]!
    pure (segment.fileOffset+(address-segment.virtualAddress)) : Except String Nat) = _
  rw [filtered]
  rfl

theorem filter_map_eq_of_forall₂ (predicate : α → Bool) (project : α → β)
    (left right : List α)
    (same : List.Forall₂ (fun a b => predicate a = predicate b ∧ project a = project b) left right) :
    (left.filter predicate).map project = (right.filter predicate).map project := by
  induction same with
  | nil => rfl
  | cons first rest ih =>
    rcases first with ⟨decision,value⟩
    simp only [List.filter_cons]
    rw [decision]
    split <;> simp_all

theorem mapped_projection (segments : Array Segment) (address width : Nat) :
    mapped segments address width =
      match ((segments.filter (mappedCandidate address width)).map
        (fun segment => segment.fileOffset+(address-segment.virtualAddress))).toList with
      | [offset] => .ok offset
      | _ => .error "virtual range has no unique file-backed LOAD mapping" := by
  unfold mapped
  change (do
    let candidates := segments.filter (mappedCandidate address width)
    require (candidates.size == 1) "virtual range has no unique file-backed LOAD mapping"
    let segment := candidates[0]!
    pure (segment.fileOffset+(address-segment.virtualAddress)) : Except String Nat) = _
  generalize segments.filter (mappedCandidate address width) = candidates
  rcases candidates with ⟨items⟩
  cases items with
  | nil => simp [require,Bind.bind,Except.bind]; rfl
  | cons head tail =>
    cases tail with
    | nil => simp [require,Bind.bind,Except.bind]; rfl
    | cons next rest =>
      simp [require,Bind.bind,Except.bind]; rfl

theorem mapped_eq_of_pointwise (source target : Array Segment) (address width : Nat)
    (sizes : source.size = target.size)
    (decisions : ∀ i : Fin source.size,
      mappedCandidate address width source[i] =
        mappedCandidate address width (target[i.val]'(by have := i.isLt; omega)))
    (locations : ∀ i : Fin source.size,
      source[i].fileOffset+(address-source[i].virtualAddress) =
        (target[i.val]'(by have := i.isLt; omega)).fileOffset +
          (address-(target[i.val]'(by have := i.isLt; omega)).virtualAddress)) :
    mapped source address width = mapped target address width := by
  rw [mapped_projection,mapped_projection]
  have equal := filter_map_eq_of_forall₂ (mappedCandidate address width)
    (fun segment => segment.fileOffset+(address-segment.virtualAddress))
    source.toList target.toList
    (List.forall₂_iff_get.mpr ⟨by simpa using sizes,by
      intro i hi hj
      exact ⟨decisions ⟨i,by simpa using hi⟩,locations ⟨i,by simpa using hi⟩⟩⟩)
  simpa using congrArg (fun items => match items with
    | [offset] => Except.ok offset
    | _ => Except.error "virtual range has no unique file-backed LOAD mapping") equal

#print axioms mapped_singleton
#print axioms mapped_eq_of_pointwise
end ElfDenotation.Growth
