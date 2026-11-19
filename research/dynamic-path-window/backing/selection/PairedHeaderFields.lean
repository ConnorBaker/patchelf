import BackingPlan

namespace ElfDenotation.IsolatedLoad
open Growth Growth.FormatSpec NameOnly.RuntimeCore SharedDocument

/-- The actual decoded binding and the program row choose both fields.
No SHF_ALLOC, section name or section virtual-address premise is needed. -/
theorem paired_dynamic_fields (image : Image) (w : Program)
    (selected : image.programs[index]? = some image.layout.program)
    (moves : movedProgramOffset w image.layout.program sink = some dest) :
    (image.header.phoff.val+56*index+8,dest) ∈ offsetFields image w sink ∧
      (image.header.shoff.val+64*image.layout.binding.index+24,dest) ∈ offsetFields image w sink := by
  constructor
  · apply List.mem_append_left
    apply List.mem_filterMap.mpr
    exact ⟨(image.layout.program,index), List.mk_mem_zipIdx_iff_getElem?.mpr selected,
      by simp [moves]⟩
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨(image.layout.sectionRow,image.layout.binding.index),
      List.mk_mem_zipIdx_iff_getElem?.mpr image.layout.sectionSelected,
      by simp [moves,dynamicSectionFields]⟩

/-- Spare capacity can be retained exactly while the backing covers it. With
a longer section the PT extent supplies the complete original terminated table. -/
theorem section_window (image : Image) (w : Program)
    (moves : movedProgramOffset w image.layout.program sink = some dest)
    (tooLong : w.offset.val+w.fileSize.val-image.layout.program.offset.val <
      SectionVersions.field image.layout.sectionRow .fileSize) :
    (image.header.shoff.val+64*image.layout.binding.index+24+8,image.layout.program.fileSize.val)
      ∈ offsetFields image w sink ∧
    (image.dynamic.rows.length+1)*16 ≤ image.layout.program.fileSize.val := by
  refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr ?_), image.layout.programCapacity⟩
  exact ⟨(image.layout.sectionRow,image.layout.binding.index),
    List.mk_mem_zipIdx_iff_getElem?.mpr image.layout.sectionSelected,
    by simp [moves,dynamicSectionFields,Nat.not_le_of_lt tooLong]⟩

end ElfDenotation.IsolatedLoad
