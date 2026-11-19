import DirectSlotMeaning
import DirectSlotSection
import RuntimeRemovalProof
import GapHeaderReadback
namespace ElfDenotation.DirectSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction StrippedRemoval TrailingReactivation RequestedEffects
open SharedDynamicFormat DirectSpecification SectionVersions

/-- Both interpretations of a trailing row depend on its denoted text, protected
source reads and available slots. The old terminal residual can have any value. -/
theorem interpretAt (before : DirectBoundary.Boundary src) (mode : PathMode)
    (first next : NameOnly.RuntimeCore.Dynamic)
    (name : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size first.2.1.val=.ok text)
    (following : ((Schema.readRow before.image.order (dynamic .elf64) (position before before.image.dynamic.rows.length+16)).run src).value=.ok next)
    (zero : next.1.val=0)
    (runtimeCapacity : (before.image.dynamic.rows.length+2)*16 ≤ before.image.layout.program.fileSize.val)
    (sectionCapacity : (before.image.dynamic.rows.length+2)*16 ≤ field before.image.layout.sectionRow .fileSize)
    (fit : position before before.image.dynamic.rows.length+16 ≤ src.size) :
    let dst := fill src before.image.order (position before before.image.dynamic.rows.length) (row mode first) fit
    (∀ r ∈ guardRanges before got, ∀ i, r.1 ≤ i → i < r.1+r.2 → dst.byte i=src.byte i) →
    runtimeEntries dst=.ok (entriesMeaning before.image ++ [⟨mode.tag,some text,0⟩]) ∧
    sectionRows dst=.ok (before.image.dynamic.rows ++ [row mode first]) := by
  intro dst bytes
  have sz : dst.size=src.size := by simp [dst,fill,ScheduleMaterialization.eagerBuffer_eq]
  have original := source_row_stages before
  have head := RuntimeTrailingRemoval.header_frame original.1 sz (GapInsertion.source_header_fits before)
    (fun j => bytes (0,64) (by simp [guardRanges]) j.val (Nat.zero_le _) (by simp))
  have programs := RuntimeTrailingRemoval.table_frame original.1 head before.programsRead (fun i bound j => by
    apply bytes (before.image.header.phoff.val,before.image.header.phnum.val*56) (by simp [guardRanges])
    · dsimp; omega
    · have width := j.isLt; dsimp; omega)
  have pcap := runtimeCapacity
  have dyn := RuntimeTrailingRemoval.dynamic_frame sz before.image.layout.programSelected original.2.1
    (appendedAt before mode first next following zero _ (by omega) fit)
  have decoded := decode_sound dynamicOwners (NeededSourceFacts.source_payload before)
  have ref : (registry dynamicOwners).lookup (row mode first).1.val=none := by cases mode <;> rfl
  have pool := RuntimeTrailingRemoval.pool_frame sz decoded.2.1 (rows := before.image.dynamic.rows ++ [row mode first])
    (by change references dynamicOwners _ = references dynamicOwners _; simp [references,rowReferences_eq,ref])
  have copied (j : Fin before.image.dynamic.pool.size) : dst.byte (before.image.dynamic.pool.offset+j.val)=
      src.byte (before.image.dynamic.pool.offset+j.val) := by
    apply bytes (before.image.dynamic.pool.offset,before.image.dynamic.pool.size) (by simp [guardRanges,DirectBoundary.protectedRanges])
    · dsimp; omega
    · dsimp; exact Nat.add_lt_add_left j.isLt _
  have entries := entry_append before mode name pool sz copied head programs dyn
  obtain ⟨d,p,located,dr,_,_,_⟩ := sectionOwner_ranges before sz head bytes
  have scap := sectionCapacity
  refine ⟨entries,?_⟩
  simp only [sectionRows,located,Bind.bind,Except.bind,dr,←before.image.layout.commonStart]
  exact appendedAt before mode first next following zero _ (by omega) fit

/-- An independently useful source/request succeeds in the public constructor. Its runtime
entry denotation appends the requested path, its linking-view walker sees the same ordered
rows, and all source-elected byte observations are preserved. -/
theorem realizes (source : DirectBoundary.readBoundary src=.ok before) (mode : PathMode)
    (g : Available before text first next got) :
    ∃ dst, candidate src mode text=.ok dst ∧
      runtimeEntries dst=.ok (entriesMeaning before.image ++ [⟨mode.tag,some text,0⟩]) ∧
      sectionRows dst=.ok (before.image.dynamic.rows ++ [row mode first]) ∧
      ∀ r ∈ guardRanges before got.got, ∀ j : Fin r.2, dst.byte (r.1+j.val)=src.byte (r.1+j.val) := by
  obtain ⟨fit,built,frame⟩ := useful source mode g
  let dst := fill src before.image.order (position before before.image.dynamic.rows.length) (row mode first) fit
  have bytes := fun r mem i lo hi => guarded_byte g r mem frame i lo hi
  have seen := interpretAt before mode first next g.referent g.following g.zeros.2 g.runtimeCapacity g.sectionCapacity fit bytes
  exact ⟨dst,built,seen.1,seen.2,fun r m j => bytes r m _ (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt _)⟩
end ElfDenotation.DirectSlot
