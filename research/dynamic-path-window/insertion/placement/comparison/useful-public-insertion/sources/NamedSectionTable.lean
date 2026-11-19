import ActualSchedule
import StdFinalWriter
import SectionNamesTransport
namespace ElfDenotation.NamedSectionTable
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore NameOnly.RuntimeCore
open SectionVersions SharedDocument ScheduleAudit ScheduleMaterialization TypedGapInsertion UsefulConstruction

/-- Only the three coordinates of either moved section change. -/
def atLocation (row : Section) (loc : Location) : Section :=
  (row.1,row.2.1,row.2.2.1,Fin.ofNat _ loc.address,Fin.ofNat _ loc.offset,Fin.ofNat _ loc.size,row.2.2.2.2.2.2)

def placedRow (di pi : Nat) (d p : Location) (entry : Section × Nat) : Section :=
  if entry.2 = di then atLocation entry.1 d else if entry.2 = pi then atLocation entry.1 p else entry.1

def placedRows (rows : List Section) (di pi : Nat) (d p : Location) : List Section :=
  rows.zipIdx.map (placedRow di pi d p)

theorem get_placedRows (rows : List Section) (i : Nat) (hi : i < rows.length) :
    (placedRows rows di pi d p)[i]? = some (placedRow di pi d p (rows[i],i)) := by
  simp [placedRows,hi]

theorem placed_name (r : Section) (i : Nat) :
    field (placedRow di pi d p (r,i)) .name = field r .name := by
  unfold placedRow
  split <;> first | rfl | split <;> rfl

/-- At an in-file coordinate, resolve the last covering write against the source byte. -/
def wordAt (source : Buffer) (writes : ProgramSchedule source.size) (point : Nat) : UInt8 :=
  if h : point < source.size then
    (FinalWriter.lastWrite (writes.pht ++ writes.suffix) ⟨point,h⟩).getD (source.byte point)
  else 0

theorem emit_wordAt (source : Buffer) (writes : ProgramSchedule source.size) (point : Nat) :
    (writes.emit source).byte point = wordAt source writes point := by
  unfold ProgramSchedule.emit
  rw [eagerBuffer_eq]
  dsimp only [Buffer.byte,wordAt]
  split
  · rename_i h
    rw [FinalWriter.apply_last]
    simp only [h,↓reduceDIte]
  · rfl

/-- Field and shstrtab demands of the actual section reader, evaluated using source writes. -/
structure TableResources (before : DirectBoundary.Boundary source) (writes : ProgramSchedule source.size)
    (di pi : Nat) (d p : Location) : Prop where
  shstrDynamic : before.image.header.shstrndx.val ≠ di
  shstrPool : before.image.header.shstrndx.val ≠ pi
  row : ∀ (i : Nat) (hi : i < before.image.sections.rows.length) (j : Fin 64),
    wordAt source writes (before.image.header.shoff.val+i*64+j.val) =
      (Schema.interpret before.image.order (sectionTable .elf64)).symm
        (placedRow di pi d p (before.image.sections.rows[i],i)) j
  names : ∀ pool, before.image.sections.rows[before.image.header.shstrndx.val]? = some pool →
    ∀ j : Fin (field pool .fileSize), wordAt source writes (field pool .offset+j.val) =
      source.byte (field pool .offset+j.val)

theorem read_table (before : DirectBoundary.Boundary source) (writes : ProgramSchedule source.size)
    (res : TableResources before writes di pi d p) :
    ∃ table : Table (writes.emit source) before.image.order before.image.header,
      readTable (writes.emit source) before.image.order before.image.header = .ok table ∧
      table.rows = placedRows before.image.sections.rows di pi d p ∧
      table.names = before.image.sections.names := by
  obtain ⟨old,_,oldRows,oldNames⟩ := SectionNamesTransport.source_table before
  let expected := placedRows before.image.sections.rows di pi d p
  have count : expected.length = before.image.sections.rows.length := by simp [expected,placedRows]
  have size : (writes.emit source).size = source.size := by rw [ProgramSchedule.emit,eagerBuffer_eq]
  have headerCount : before.image.sections.rows.length = before.image.header.shnum.val := by
    rw [← oldRows]; exact Editor.table_row_count old
  have rowsRead : readSections (writes.emit source) before.image.order before.image.header = .ok expected := by
    rw [SectionTableFrame.read_table_of_growth old.rowsObserved (by omega : source.size ≤ (writes.emit source).size)]
    apply congrArg Except.ok
    apply List.ext_getElem
    · simp [count,headerCount]
    · intro i _ hi
      have bound : i < before.image.sections.rows.length := by simpa only [count] using hi
      simp only [List.getElem_map,List.getElem_range,expected,placedRows,List.getElem_zipIdx,Nat.zero_add]
      unfold SectionTableFrame.row
      apply (Schema.interpret before.image.order (sectionTable .elf64)).eq_symm_apply.mp
      funext j
      exact (emit_wordAt ..).trans (res.row i bound j)
  have sel := (Editor.table_names_pool old).1
  rw [oldRows] at sel
  have chosen : expected[before.image.header.shstrndx.val]? = some old.namesPool := by
    have inRange := (List.getElem?_eq_some_iff.mp sel).1
    have same := (List.getElem?_eq_some_iff.mp sel).2
    rw [get_placedRows _ _ inRange]
    simp only [placedRow,res.shstrDynamic,res.shstrPool,↓reduceIte,same]
  have nameEq : ∀ i (hi : i < expected.length) (hj : i < old.rows.length),
      field expected[i] .name = field old.rows[i] .name := by
    intro i hi hj
    simp only [expected,placedRows,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,placed_name]
    simp [oldRows]
  have names := SectionNamesTransport.readNames_transport old (writes.emit source) expected old.namesPool
    (by omega) (by rw [count,oldRows]) nameEq chosen rfl rfl rfl (fun j =>
      (emit_wordAt ..).trans (res.names _ sel j))
  let table : Table (writes.emit source) before.image.order before.image.header :=
    ⟨expected,rowsRead,old.namesPool,old.names,names⟩
  have attach {α : Type} {value : α} {act : Except String α} (ok : act = .ok value) :
      MonadAttach.attach act = .ok ⟨value,ok⟩ := by subst act; rfl
  refine ⟨table,?_,rfl,oldNames⟩
  unfold readTable
  rw [attach rowsRead]
  simp only [Bind.bind,Except.bind]
  rw [attach names]
  rfl

end ElfDenotation.NamedSectionTable
