import ScalarPHTReadback
import SectionNamesConstruction
namespace ElfDenotation.DirectBoundary
open Growth

/-- A Boundary carries exactly the three successful observations of its source. -/
theorem Boundary.readback (b : Boundary source) : readBoundary source = .ok b := by
  have attached {α : Type} {result : Except String α} {x : α} (h : result = .ok x) :
      MonadAttach.attach result = .ok ⟨x,h⟩ := by cases h; rfl
  unfold readBoundary
  rw [attached b.imageRead]
  simp only [Bind.bind,Except.bind]
  rw [attached b.hashCaptureRead]
  simp only
  rw [attached b.definitionCaptureRead]
  rfl

end ElfDenotation.DirectBoundary

namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore SectionVersions UsefulConstruction

/-- Reading the input, inserting the requested path, and reading the emitted
    structural tables all use the executable interpretations. -/
theorem construct_structures
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (sourceAt : before.image.sections.rows[before.image.header.shstrndx.val]? = some pool) :
    let fields := sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps
    keepsBytes source before.image.order fields 0 64 = true →
    GapReusingSections.keepsSections source before.image fields = true →
    keepsBytes source before.image.order fields
      (before.image.header.shoff.val+before.image.header.shstrndx.val*64) 64 = true →
    keepsBytes source before.image.order fields (field pool .offset) (field pool .fileSize) = true →
    ∃ target, ∃ table : Table target before.image.order before.image.header,
      (DirectBoundary.readBoundary source >>= fun doc => constructReusing source doc mode path) = .ok target ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok
        (scalarProgramRows source before.image.order before.image.header fields) ∧
      readTable target before.image.order before.image.header = .ok table ∧
      table.names = before.image.sections.names ∧
      table.rows.map SectionRetainedFields.residual = before.image.sections.rows.map SectionRetainedFields.residual := by
  intro fields header sections namesRow namesBytes
  obtain ⟨target,built,_,headerRead,programs⟩ := construct_programs c header
  change constructReusing source before mode path = .ok target at built
  obtain ⟨s,bs,rows,_,sectionRead,residual,_⟩ := GapReusingSections.construct_sections c header sections
  obtain ⟨u,table,bu,tableRead,names⟩ := construct_named_table c sourceAt sections namesRow namesBytes
  have hs : s = target := Except.ok.inj (bs.symm.trans built)
  have hu : u = target := Except.ok.inj (bu.symm.trans built)
  subst s u
  have rowsEq : table.rows = rows := Except.ok.inj (table.rowsObserved.symm.trans sectionRead)
  exact ⟨target,table,by rw [before.readback]; exact built,headerRead,programs,tableRead,names,rowsEq ▸ residual⟩
end ElfDenotation.GapInsertion
