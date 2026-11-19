import DirectSlot
import SourceProgramReadback
namespace ElfDenotation.DirectSlot
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore UsefulConstruction ScheduleAudit ScheduleMaterialization TrailingReactivation
open StrippedRemoval RequestedEffects
def row (mode : PathMode) (first : NameOnly.RuntimeCore.Dynamic) : NameOnly.RuntimeCore.Dynamic :=
  (⟨mode.tag,by cases mode <;> decide⟩,first.2)

theorem read_fill (fit : off+16 ≤ file.size) :
    ((Schema.readRow order (dynamic .elf64) off).run (fill file order off last fit)).value = .ok last := by
  apply rowDemand_readback_compatible order (dynamic .elf64) off last
    (⟨16,⟨off,fit⟩,(Schema.interpret order (dynamic .elf64)).symm last⟩ : Assignment file.size)
  · simp only [rowDemand,wireDemand,show rowSize (dynamic .elf64) = 16 from rfl,dite_eq_left fit]
    rfl
  · simp
  · simp

theorem fill_frame (seen : ((Schema.readRow order (dynamic .elf64) off).run file).value=.ok first)
    (mode : PathMode) (fit : off+16 ≤ file.size) (i : Nat) (away : i<off ∨ off+8≤i) :
    (fill file order off (row mode first) fit).byte i=file.byte i := by
  by_cases within : off ≤ i ∧ i<off+16
  · let j : Fin 16 := ⟨i-off,by omega⟩
    have pos : off+j.val=i := by dsimp [j]; omega
    have a := (source_row_wire _ order (dynamic .elf64) off (row mode first) (read_fill fit)).2 j
    have b := (source_row_wire file _ _ _ _ seen).2 j
    have same := WholeRootIntegration.ColumnFrame.wire_frame order (dynamic .elf64) (fun k => k == 0)
      first (row mode first) (by simp [FormatSpec.dynamic,wordBytes,WholeRootIntegration.ColumnFrame.Agree,row]) j
      (by simp [WholeRootIntegration.ColumnFrame.Outside,FormatSpec.dynamic,wordBytes]; dsimp [j]; omega)
    rw [pos] at a b
    exact a.symm.trans (same.trans b)
  · by_cases h : i < file.size
    · unfold fill
      rw [eagerBuffer_eq]
      simp [Buffer.byte,h,applyAssignments,Assignment.apply,Field.putBytes,within]
    · simp [fill,eagerBuffer_eq,Buffer.byte,h]

/-- Each condition is a property of the current source, requested mode/text and
selected carrier. The following row is read in the source, independently of any edit. -/
structure Available (before : DirectBoundary.Boundary src) (text : Text)
    (first next : NameOnly.RuntimeCore.Dynamic) (got : RuntimeGOT.Observation) : Prop where
  pathless : ∀ r ∈ before.image.dynamic.rows, r.1.val ≠ 15 ∧ r.1.val ≠ 29
  runtimeCapacity : (before.image.dynamic.rows.length+2)*16 ≤ before.image.layout.program.fileSize.val
  sectionCapacity : (before.image.dynamic.rows.length+2)*16 ≤ SectionVersions.field before.image.layout.sectionRow .fileSize
  slot : ((Schema.readRow before.image.order (dynamic .elf64) (position before before.image.dynamic.rows.length)).run src).value=.ok first
  following : ((Schema.readRow before.image.order (dynamic .elf64) (position before before.image.dynamic.rows.length+16)).run src).value=.ok next
  zeros : first.1.val=0 ∧ next.1.val=0
  referent : readText src before.image.dynamic.pool.offset before.image.dynamic.pool.size first.2.1.val=.ok text
  gotRead : RuntimeGOT.observe src = .ok got
  clear : ∀ r ∈ guardRanges before got.got, r.2=0 ∨ Apart r.1 r.2 (position before before.image.dynamic.rows.length) 8

theorem useful (source : DirectBoundary.readBoundary src=.ok before) (mode : PathMode)
    (g : Available before text first next got) :
    let off := position before before.image.dynamic.rows.length
    ∃ fit, candidate src mode text=.ok (fill src before.image.order off (row mode first) fit) ∧
      ∀ i, i<off ∨ off+8≤i → (fill src before.image.order off (row mode first) fit).byte i=src.byte i := by
  intro off
  have fit := (source_row_wire _ _ _ _ _ g.slot).1
  have nonpath : before.image.dynamic.rows.all (fun r => r.1.val != 15 && r.1.val != 29)=true := by
    simpa only [List.all_eq_true,Bool.and_eq_true,bne_iff_ne] using g.pathless
  have clear : (guardRanges before got.got).all (fun (start,len) => len == 0 || decide (Apart start len off 8)) = true := by
    simpa only [List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using g.clear
  obtain ⟨addr,size,old,mapped,origin⟩ := SharedDynamicFormat.decodePool_selected
    (SharedDynamicFormat.decode_sound dynamicOwners (NeededSourceFacts.source_payload before)).2.1
  change required before.image.dynamic.rows 5 = .ok before.image.dynamic.pool.address at addr
  change required before.image.dynamic.rows 10 = .ok before.image.dynamic.pool.size at size
  have fields := mapExtent_fields mapped
  change off+16 ≤ src.size at fit
  refine ⟨fit,?_,fill_frame g.slot mode fit⟩
  have chk : check src before=.ok () := by
    change ((guardRanges before got.got).all (fun (start,len) => len == 0 || decide (Apart start len (position before before.image.dynamic.rows.length) 8))) = true at clear
    simp only [check,g.runtimeCapacity,g.sectionCapacity,decide_true,Bool.and_self,g.gotRead,clear,require,↓reduceIte,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [candidate,source,chk,activate,g.runtimeCapacity,(source_row_stages before).1,before.programsRead,(source_row_stages before).2.1,
    nonpath,before.image.layout.programSelected,show before.image.layout.program.offset.val+before.image.dynamic.rows.length*16=off from rfl,
    show ((Schema.readRow before.image.order (dynamic .elf64) off).run src).value=.ok first from g.slot,
    show ((Schema.readRow before.image.order (dynamic .elf64) (off+16)).run src).value=.ok next from g.following,g.zeros.1,g.zeros.2,addr,size,mapped,origin,fields.2,g.referent,fit,require,row,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

  rfl

end ElfDenotation.DirectSlot
