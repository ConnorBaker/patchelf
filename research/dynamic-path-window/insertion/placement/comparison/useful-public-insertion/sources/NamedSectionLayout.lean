import NamedSectionAssociation
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction

def payload (before : DirectBoundary.Boundary source) (d p : Location) : SharedSectionFormat.Payload :=
  ⟨ownedRows before d p,before.image.sections.names,before.image.sections.bindings,before.image.header.shstrndx.val⟩

theorem selected_row (before : DirectBoundary.Boundary source) :
    (ownedRows before d p)[dynamicIndex before]? = some (atLocation before.image.layout.sectionRow d) := by
  have selected := before.image.layout.sectionSelected
  have index := List.getElem?_eq_some_iff.mp selected
  unfold ownedRows
  rw [get_placedRows _ _ index.1,index.2]
  simp only [placedRow,↓reduceIte]

/-- The DYNAMIC program occurrence, its selected section binding, and the terminated
count determine the result of the actual checkLayout. -/
theorem layout (before : DirectBoundary.Boundary source) (d p : Location)
    (programs : List Program) (entries : List NameOnly.RuntimeCore.Dynamic) (dyn : Program)
    (selection : programs.filter (fun row => row.kind.val == 2) = [dyn])
    (offset : dyn.offset.val = d.offset) (capacity : (entries.length+1)*16 ≤ dyn.fileSize.val)
    (sectionCapacity : (entries.length+1)*16 ≤ d.size) (width : d.size < 2^64) :
    ∃ result : LayoutCompatibility programs (payload before d p) entries,
      checkLayout programs (payload before d p) entries = .ok result ∧ result.program = dyn ∧
      result.binding = before.image.layout.binding ∧ result.sectionRow = atLocation before.image.layout.sectionRow d := by
  let row := atLocation before.image.layout.sectionRow d
  have selected : (payload before d p).rows[before.image.layout.binding.index]? = some row := selected_row before
  have bound : d.offset < 256^8 := by rw [← offset]; exact dyn.offset.isLt
  have common : dyn.offset.val = field row .offset := by
    change dyn.offset.val = d.offset % (256^8)
    rwa [Nat.mod_eq_of_lt bound]
  have space : (entries.length+1)*16 ≤ field row .fileSize := by
    change _ ≤ d.size % (256^8)
    rwa [Nat.mod_eq_of_lt width]
  have boundBinding : (payload before d p).bindings.filter (fun row => row.role == .dynamic) =
      [before.image.layout.binding] := before.image.layout.bindingSelected
  unfold checkLayout
  split
  · rename_i program selectedProgram
    have eq : dyn = program := by simpa only [List.cons.injEq,and_true] using selection.symm.trans selectedProgram
    subst program
    split
    · rename_i binding selectedBinding
      have eq : before.image.layout.binding = binding := by simpa using boundBinding.symm.trans selectedBinding
      subst binding
      split
      · rename_i sec h
        have eq := Option.some.inj (selected.symm.trans h)
        subst sec
        rw [dite_eq_left ⟨common,capacity,space⟩]
        exact ⟨_,rfl,rfl,rfl,rfl⟩
      · simp_all
    · rename_i absent
      exact False.elim (absent _ boundBinding)
  · rename_i absent
    exact False.elim (absent _ selection)

end ElfDenotation.NamedSectionTable
