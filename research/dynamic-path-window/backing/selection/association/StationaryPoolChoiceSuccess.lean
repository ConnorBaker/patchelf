import StationaryPoolChoice
namespace ElfDenotation.StationaryPoolChoice
open Growth DirectBoundary NameOnly.RuntimeCore SharedLoadGeometry IsolatedLoad ScheduleAudit ScalarDescriptionProbe NoteSwapRemoval

/-- Finite source representation family: identity, or one bounded NOTE exchange preserving LOAD order. -/
def AllowedOrder (image : SharedDocument.Image) (length : Nat) (pair : Nat × Nat) : Prop :=
  pair = (0,0) ∨ ∃ noteRow note row i,
    image.programs.zipIdx.filter (fun (p,_) => p.kind.val == 4) = [(noteRow,note)] ∧
    image.header.phentsize.val = 56 ∧ image.header.phnum.val = image.programs.length ∧
    image.header.phoff.val+56*image.programs.length ≤ length ∧
    (row,i) ∈ image.programs.zipIdx ∧
    (row.kind.val == 1 && image.programs.zipIdx.any (fun (p,j) =>
      p.kind.val == 1 && min i note < j && j < max i note)) = false ∧
    pair = (image.header.phoff.val+56*i,image.header.phoff.val+56*note)

private def offer (image : SharedDocument.Image) (note : Nat) (accepts : Nat → Nat → Bool)
    (item : Program × Nat) : Option {pair : Nat × Nat // accepts pair.1 pair.2 = true} :=
  let (row,i) := item
  let crosses := row.kind.val == 1 && image.programs.zipIdx.any (fun (p,j) =>
    p.kind.val == 1 && min i note < j && j < max i note)
  if crosses then none
  else if ok : accepts (image.header.phoff.val+56*i) (image.header.phoff.val+56*note) then
    some ⟨(image.header.phoff.val+56*i,image.header.phoff.val+56*note),ok⟩
  else none

/-- A compatible member of the finite family suffices for the actual search. -/
theorem selectOrder_complete (image : SharedDocument.Image) (length : Nat) (accepts : Nat → Nat → Bool)
    (available : ∃ pair, AllowedOrder image length pair ∧ accepts pair.1 pair.2 = true) :
    ∃ chosen, selectOrder image length accepts = .ok chosen ∧ AllowedOrder image length chosen.val := by
  by_cases fixed : accepts 0 0 = true
  · exact ⟨⟨(0,0),fixed⟩,by simp [selectOrder,fixed,Pure.pure,Except.pure],Or.inl rfl⟩
  obtain ⟨pair,allowed,accepted⟩ := available
  rcases allowed with rfl | ⟨noteRow,note,row,i,unique,stride,count,fits,member,cross,rfl⟩
  · exact False.elim (fixed accepted)
  have equation : selectOrder image length accepts =
      match image.programs.zipIdx.findSome? (offer image note accepts) with
      | none => .error "no admitted header order preserves the string table endpoints"
      | some chosen => .ok chosen := by
    simp [selectOrder,fixed,unique,stride,count,fits,require,Bind.bind,Except.bind,Pure.pure,Except.pure]
    delta offer
    dsimp only
    cases h : image.programs.zipIdx.findSome? (offer image note accepts) with
    | none => delta offer at h; dsimp only at h; rw [h]; rfl
    | some value => delta offer at h; dsimp only at h; rw [h]
  cases found : image.programs.zipIdx.findSome? (offer image note accepts) with
  | none =>
    have impossible := List.findSome?_eq_none_iff.mp found (row,i) member
    dsimp only [offer] at impossible
    rw [cross] at impossible
    simp only [Bool.false_eq_true,↓reduceIte,accepted] at impossible
    cases impossible
  | some chosen =>
    refine ⟨chosen,by simp only [equation,found],Or.inr ?_⟩
    obtain ⟨⟨actual,j⟩,present,offered⟩ := List.exists_of_findSome?_eq_some found
    dsimp only [offer] at offered
    split at offered
    · contradiction
    · next noCross =>
      split at offered
      · cases offered
        exact ⟨noteRow,note,actual,j,unique,stride,count,fits,present,
          Bool.eq_false_iff.mpr noCross,rfl⟩
      · contradiction

/-- Returned exchanges are two complete rows inside the original PHT extent. -/
theorem allowedOrder_bounds (allowed : AllowedOrder image length pair) :
    pair = (0,0) ∨
      image.header.phoff.val ≤ pair.1 ∧ pair.1+56 ≤ image.header.phoff.val+56*image.programs.length ∧
      image.header.phoff.val ≤ pair.2 ∧ pair.2+56 ≤ image.header.phoff.val+56*image.programs.length ∧
      image.header.phoff.val+56*image.programs.length ≤ length := by
  rcases allowed with fixed | ⟨noteRow,note,row,i,unique,_,_,fits,member,_,rfl⟩
  · exact Or.inl fixed
  · have noteMember : (noteRow,note) ∈ image.programs.zipIdx :=
      List.mem_of_mem_filter (by rw [unique]; simp)
    have ib := List.mem_zipIdx' member
    have nb := List.mem_zipIdx' noteMember
    exact Or.inr ⟨by omega,by omega,by omega,by omega,fits⟩

/-- The two source-computed bytes required by the stationary pool interpretation. -/
def EndpointValues (source : Buffer) (order : ByteOrder) (updates : List (OffsetUpdate source.size))
    (start width a b : Nat) : Prop :=
  ∃ h : 0 < width ∧ start+width ≤ source.size ∧ origin a b start < source.size ∧
      origin a b (start+width-1) < source.size,
    let bytes := applyAssignments (updates.map (OffsetUpdate.assignment order)) source.bytes
    bytes ⟨origin a b start,h.2.2.1⟩ = 0 ∧ bytes ⟨origin a b (start+width-1),h.2.2.2⟩ = 0

theorem compatible_iff_values : compatible source order updates start width a b = true ↔
    EndpointValues source order updates start width a b := by
  unfold compatible EndpointValues
  dsimp only
  split <;> simp_all

/-- Source-only allocation geography and one compatible representation imply actual choice success. -/
theorem choose_complete (source : Buffer) (before : Boundary source) (page : Nat) (rw : Program)
    (unique : before.image.programs.filter (fun row => row.kind.val == 1 && row.flags.val == 6) = [rw])
    (stationary : mapped (segments (BackingMapping.programs before.image.programs rw
      (CongruentPlacement.afterHeaderPage source.size rw.address.val rw.alignment.val before.image.header.phoff.val page)))
      before.image.dynamic.pool.address before.image.dynamic.pool.size = .ok before.image.dynamic.pool.offset)
    (good : GoodOffsets source.size (offsetFields before.image rw
      (CongruentPlacement.afterHeaderPage source.size rw.address.val rw.alignment.val before.image.header.phoff.val page)))
    (available : ∃ pair, AllowedOrder before.image source.size pair ∧
      EndpointValues source before.image.order (offsetUpdates _ good)
        before.image.dynamic.pool.offset before.image.dynamic.pool.size pair.1 pair.2) :
    ∃ pair, choose source before page = .ok pair ∧ AllowedOrder before.image source.size pair ∧
      compatible source before.image.order (offsetUpdates _ good)
        before.image.dynamic.pool.offset before.image.dynamic.pool.size pair.1 pair.2 = true := by
  have candidate : ∃ pair, AllowedOrder before.image source.size pair ∧
      compatible source before.image.order (offsetUpdates _ good)
        before.image.dynamic.pool.offset before.image.dynamic.pool.size pair.1 pair.2 = true := by
    obtain ⟨pair,allowed,values⟩ := available
    exact ⟨pair,allowed,compatible_iff_values.mpr values⟩
  obtain ⟨chosen,selected,allowed⟩ := selectOrder_complete before.image source.size _ candidate
  refine ⟨chosen.val,?_,allowed,chosen.property⟩
  simp [choose,unique,stationary,require,good,selected,Bind.bind,Except.bind,Pure.pure,Except.pure]
end ElfDenotation.StationaryPoolChoice
