import ShrinkDescriptorAction
import ShrinkSpanFrame
import GapHeaderReadback
namespace ElfDenotation.SameRootShrink
open Growth Growth.FormatSpec ScalarDescriptionProbe NameOnly.RuntimeCore UsefulConstruction GapInsertion LocalRoles SectionVersions

def updateOne (xs : List α) (k : Nat) (f : α → α) :=
  xs.zipIdx.map fun (x,i) => if i = k then f x else x

private theorem table_map (xs : List α) (old fresh : Nat → α) (k : Nat) (f : α → α)
    (obs : (List.range n).map old = xs)
    (reads : ∀ i < n, fresh i = if i = k then f (old i) else old i) :
    (List.range n).map fresh = updateOne xs k f := by
  subst xs
  apply List.ext_getElem
  · simp [updateOne]
  · intro i hi _
    have h : i < n := by simpa using hi
    simpa [updateOne] using reads i h

/-- The two size-bearing rows may change. The source-selected header and every
    other declared physical row have explicit numeric interval licences. -/
structure TableLayout (before : DirectBoundary.Boundary src) (idx : Nat) : Prop where
  header : Clear before idx 0 64
  pt : ∀ i < before.image.header.phnum.val, i ≠ idx → Clear before idx (before.image.header.phoff.val+i*56) 56
  st : ∀ i < before.image.header.shnum.val, i ≠ before.image.layout.binding.index →
    Clear before idx (before.image.header.shoff.val+i*64) 64
  programFit : before.image.header.phoff.val+idx*56+56 ≤ src.size
  sectionFit : before.image.header.shoff.val+before.image.layout.binding.index*64+64 ≤ src.size
  beforeTail : before.image.header.phoff.val+idx*56+56 ≤ before.image.layout.program.offset.val
  afterTail : before.image.layout.program.offset.val+(before.image.layout.program.fileSize.val-16) ≤
    before.image.header.shoff.val+before.image.layout.binding.index*64

theorem construct_tables (before : DirectBoundary.Boundary src) (s : Source before index) (layout : TableLayout before index) :
    let n := before.image.layout.program.fileSize.val-16
    ∃ target, construct src before = .ok target ∧ target.size = src.size ∧
      runtimeHeader target = .ok (before.image.order,before.image.header) ∧
      readPrograms target before.image.order before.image.header = .ok (updateOne before.image.programs index (resizeProgram · n)) ∧
      readSections target before.image.order before.image.header =
        .ok (updateOne before.image.sections.rows before.image.layout.binding.index (resizeSection · n)) := by
  intro n
  obtain ⟨t,build,sz,prog,sec⟩ := changed_descriptors before s layout.programFit layout.sectionFit layout.beforeTail layout.afterTail
  obtain ⟨other,build',_,frame,_⟩ := construct_frames before s
  cases Except.ok.inj (build.symm.trans build')
  have head := runtimeHeader_of_bytes before sz (source_header_fits before)
    (by simpa only [Nat.zero_add] using frame 0 64 layout.header)
  obtain ⟨t0,_,eq⟩ := SharedSectionFormat.decodeOwnedWith_rows (source_row_stages before).2.2
  have sourceSections : readSections src before.image.order before.image.header = .ok before.image.sections.rows := eq ▸ t0.rowsObserved
  refine ⟨t,build,sz,head,?_,?_⟩
  · rw [ProgramTableMeaning.runtime_table head]
    apply congrArg Except.ok
    apply table_map _ _ _ _ _ (Except.ok.inj ((ProgramTableMeaning.runtime_table (source_row_stages before).1).symm.trans before.programsRead))
    intro i hi
    by_cases h : i = index
    · subst i; simpa only [ite_true] using prog
    · rw [ite_eq_right h]
      apply congrArg (programInterpret ⟨.elf64,before.image.order⟩)
      exact funext (frame _ 56 (layout.pt i hi h))
  · rw [SectionTableFrame.read_table_of_growth sourceSections sz.ge]
    apply congrArg Except.ok
    apply table_map _ _ _ _ _ (Except.ok.inj ((SectionTableFrame.read_table_of_growth sourceSections (Nat.le_refl _)).symm.trans sourceSections))
    intro i hi
    by_cases h : i = before.image.layout.binding.index
    · subst i; simpa only [ite_true] using sec
    · rw [ite_eq_right h]
      apply congrArg (Schema.interpret before.image.order (sectionTable .elf64))
      exact funext (frame _ 64 (layout.st i hi h))
end ElfDenotation.SameRootShrink
