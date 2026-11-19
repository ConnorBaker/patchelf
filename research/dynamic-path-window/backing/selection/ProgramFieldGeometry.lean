import BackingPlan

namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore LocalRoles SharedFormat SharedDocument

/-- Every generated field is owned by a decoded table row. -/
theorem field_location (image : Image) (member : x ∈ offsetFields image w sink) :
    (∃ j r, image.programs[j]? = some r ∧ x.1 = image.header.phoff.val+56*j+8 ∧
      movedProgramOffset w r sink = some x.2) ∨
    (∃ j < image.sections.rows.length, let start := image.header.shoff.val+64*j
      x.1 = start+24 ∨ x.1 = start+32) := by
  rcases List.mem_append.mp member with program | sectionMem
  · obtain ⟨⟨r,j⟩,mem,entry⟩ := List.mem_filterMap.mp program
    cases moved : movedProgramOffset w r sink with
    | none => simp [moved] at entry
    | some dest =>
      simp [moved] at entry
      subst x
      exact Or.inl ⟨j,r,List.mk_mem_zipIdx_iff_getElem?.mp mem,rfl,moved⟩
  · obtain ⟨⟨r,j⟩,mem,entry⟩ := List.mem_flatMap.mp sectionMem
    refine Or.inr ⟨j,(List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)).1,?_⟩
    dsimp only at entry ⊢
    split at entry
    · split at entry
      · simp at entry
      · unfold dynamicSectionFields at entry
        split at entry <;> simp at entry
        · subst x; exact Or.inl rfl
        · rcases entry with h | h <;> subst x <;> simp
    · split at entry <;> simp at entry
      subst x; exact Or.inl rfl

def SeparateTables (image : Image) : Prop :=
  image.header.phoff.val+56*image.programs.length ≤ image.header.shoff.val ∨
    image.header.shoff.val+64*image.sections.rows.length ≤ image.header.phoff.val

/-- Only a row's own source-calculated offset write can touch that program row. -/
theorem program_field_frame (image : Image) (w row : Program)
    (atRow : image.programs[i]? = some row) (tables : SeparateTables image)
    (member : x ∈ offsetFields image w sink) :
    let start := image.header.phoff.val+56*i
    x.1+8 ≤ start ∨ start+56 ≤ x.1 ∨
      (x.1 = start+8 ∧ movedProgramOffset w row sink = some x.2) := by
  have iBound := (List.getElem?_eq_some_iff.mp atRow).1
  rcases field_location image member with ⟨j,r,pos,loc,move⟩ | ⟨j,hj,loc⟩
  · by_cases same : i = j
    · subst j; rw [atRow] at pos; cases pos
      exact Or.inr (Or.inr ⟨loc,move⟩)
    · dsimp; omega
  · dsimp at loc ⊢
    unfold SeparateTables at tables
    omega

/-- Changes to section offsets and sizes preserve the four bytes of every section kind. -/
theorem section_kind_frame (image : Image) (i : Nat) (inside : i < image.sections.rows.length)
    (tables : SeparateTables image) (member : x ∈ offsetFields image w sink) :
    x.1+8 ≤ image.header.shoff.val+64*i+4 ∨ image.header.shoff.val+64*i+8 ≤ x.1 := by
  rcases field_location image member with ⟨j,r,pos,loc,_⟩ | ⟨j,_,loc⟩
  · have := (List.getElem?_eq_some_iff.mp pos).1
    unfold SeparateTables at tables
    omega
  · dsimp at loc
    by_cases j = i <;> omega

end ElfDenotation.IsolatedLoad
