import SectionTableFrame
namespace ElfDenotation.SectionRetainedFields
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore UsefulConstruction
open WholeRootIntegration.ColumnFrame SectionTableFrame

def coordinates (index : Nat) : Bool := decide (3 ≤ index ∧ index < 6)

theorem outside_coordinates (i : Fin (rowSize (sectionTable .elf64)))
    (outside : Outside (sectionTable .elf64) coordinates i.val) : i.val < 16 ∨ 40 ≤ i.val := by
  simp [Outside,sectionTable,wordBytes,coordinates] at outside
  omega

/-- Every field except the three coordinates agrees positionally, on actual table rows. -/
theorem table (before : DirectBoundary.Boundary source) (growth : source.size ≤ target.size)
    (frame : ∀ i < before.image.sections.rows.length, ∀ j : Fin 64,
      (j.val < 16 ∨ 40 ≤ j.val) →
      target.byte (before.image.header.shoff.val+i*64+j.val) =
        source.byte (before.image.header.shoff.val+i*64+j.val)) :
    ∃ rows, SectionVersions.readSections target before.image.order before.image.header = .ok rows ∧
      rows.length = before.image.sections.rows.length ∧
      ∀ (i : Nat) (hi : i < before.image.sections.rows.length) (hj : i < rows.length),
        Agree (sectionTable .elf64) coordinates before.image.sections.rows[i]
          rows[i] := by
  obtain ⟨oldTable,_,sameRows⟩ := SharedSectionFormat.decodeOwnedWith_rows (source_row_stages before).2.2
  have oldRead : SectionVersions.readSections source before.image.order before.image.header =
      .ok before.image.sections.rows := by simpa only [sameRows] using oldTable.rowsObserved
  have count : before.image.sections.rows.length = before.image.header.shnum.val := by
    simpa only [sameRows] using SectionVersions.Editor.table_row_count oldTable
  let rows := (List.range before.image.header.shnum.val).map
    (fun i => row target before.image.order (before.image.header.shoff.val+i*64))
  have length : rows.length = before.image.sections.rows.length := by simp [rows,count]
  refine ⟨rows,read_table_of_growth oldRead growth,length,?_⟩
  intro i hi hj
  have oldRow := source_section_row before i hi
  have sourceFit := (source_row_wire source _ _ _ _ oldRow).1
  change before.image.header.shoff.val+i*64+64 ≤ source.size at sourceFit
  have decoded : row source before.image.order (before.image.header.shoff.val+i*64) =
      before.image.sections.rows[i] := Except.ok.inj ((read_row sourceFit).symm.trans oldRow)
  rw [← decoded]
  change Agree (sectionTable .elf64) coordinates _ (rows[i])
  simp only [rows,List.getElem_map,List.getElem_range]
  apply interpret_frame
  intro j outside
  exact frame i hi j (outside_coordinates j outside)

def residual (r : SectionVersions.Section) : List Nat :=
  [.name,.kind,.flags,.link,.info,.alignment,.entrySize].map (SectionVersions.field r)

theorem residual_eq (old fresh : SectionVersions.Section)
    (columns : Agree (sectionTable .elf64) coordinates old fresh) : residual old = residual fresh := by
  have name := columns.1 (by decide)
  have kind := columns.2.1 (by decide)
  have flags := columns.2.2.1 (by decide)
  have link := columns.2.2.2.2.2.2.1 (by decide)
  have info := columns.2.2.2.2.2.2.2.1 (by decide)
  have align := columns.2.2.2.2.2.2.2.2.1 (by decide)
  have stride := columns.2.2.2.2.2.2.2.2.2.1 (by decide)
  simp [residual,SectionVersions.field,Schema.lookup,sectionTable,name,kind,flags,link,info,align,stride]

theorem kinds_eq (old fresh : SectionVersions.Section)
    (columns : Agree (sectionTable .elf64) coordinates old fresh) :
    SectionVersions.field old .kind = SectionVersions.field fresh .kind := by
  have same := congrArg Fin.val (columns.2.1 (by decide))
  simpa [SectionVersions.field,Schema.lookup,sectionTable] using same

/-- The actual target reader retains every residual column and every ordered kind. -/
theorem observations (before : DirectBoundary.Boundary source) (growth : source.size ≤ target.size)
    (frame : ∀ i < before.image.sections.rows.length, ∀ j : Fin 64,
      (j.val < 16 ∨ 40 ≤ j.val) → target.byte (before.image.header.shoff.val+i*64+j.val) =
        source.byte (before.image.header.shoff.val+i*64+j.val)) :
    ∃ rows, SectionVersions.readSections target before.image.order before.image.header = .ok rows ∧
      rows.map residual = before.image.sections.rows.map residual ∧
      rows.map (fun r => SectionVersions.field r .kind) =
        before.image.sections.rows.map (fun r => SectionVersions.field r .kind) := by
  obtain ⟨rows,read,length,columns⟩ := table before growth frame
  have projected {β : Type} (f : SectionVersions.Section → β)
      (law : ∀ a b, Agree (sectionTable .elf64) coordinates a b → f a = f b) :
      rows.map f = before.image.sections.rows.map f := by
    apply List.ext_getElem
    · simp [length]
    · intro i hi hj
      simp only [List.getElem_map]
      exact (law _ _ (columns i (by simpa using hj) (by simpa using hi))).symm
  exact ⟨rows,read,projected residual residual_eq,projected _ kinds_eq⟩
end ElfDenotation.SectionRetainedFields
