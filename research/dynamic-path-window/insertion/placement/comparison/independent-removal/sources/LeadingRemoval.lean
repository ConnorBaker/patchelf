import RemovalSourceFacts
import FixedRemovalMeaning
import NeededSourceFacts
namespace ElfDenotation.CommonRemoval
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedDocument DirectBoundary
open NameOnly.RuntimeCore RuntimeSymbolBindings RuntimeTrailingRemoval SharedDynamicFormat UsefulConstruction
open ScheduleAudit ScheduleMaterialization

@[mk_iff] structure Leading (b : Boundary src) (first : NameOnly.RuntimeCore.Dynamic) (tail : List NameOnly.RuntimeCore.Dynamic) : Prop where
  rows : b.image.dynamic.rows = first::tail
  path : first.1.val = 15 ∨ first.1.val = 29
  unique : ∀ r ∈ tail, retained r = true
  extent : b.image.layout.program.fileSize.val = (tail.length+2)*16
  fits : b.image.layout.program.offset.val+b.image.layout.program.fileSize.val ≤ src.size
  header : 64 ≤ b.image.layout.program.offset.val
  pht : Apart b.image.header.phoff.val (b.image.header.phnum.val*56)
    b.image.layout.program.offset.val (b.image.layout.program.fileSize.val-16)
  pool : Apart b.image.dynamic.pool.offset b.image.dynamic.pool.size
    b.image.layout.program.offset.val (b.image.layout.program.fileSize.val-16)

local instance : DecidableEq NameOnly.RuntimeCore.Dynamic := by
  change DecidableEq (Word .elf64 × Word .elf64 × Unit)
  infer_instance

instance : Decidable (Leading b first tail) := decidable_of_iff _ (leading_iff ..).symm

theorem emit_frame (src : Buffer) (base size : Nat) (fit : base+(size-16) ≤ src.size)
    (outside : i < base ∨ base+(size-16) ≤ i) :
    (FixedRootRemoval.emit src base size fit).byte i = src.byte i := by
  have miss : ¬(base ≤ i ∧ i < base+(size-16)) := by omega
  rw [FixedRootRemoval.emit,eagerBuffer_eq]
  by_cases bound : i < src.size <;> simp [Buffer.byte,applyAssignments,Assignment.apply,Field.putBytes,miss,bound]

def leadOutput (b : Boundary src) (g : Leading b first tail) : Buffer :=
  FixedRootRemoval.emit src b.image.layout.program.offset.val b.image.layout.program.fileSize.val (by have := g.fits; omega)

theorem lead_reads (b : Boundary src) (g : Leading b first tail) :
    let dst := leadOutput b g
    let base := b.image.layout.program.offset.val
    let width := b.image.layout.program.fileSize.val-16
    let s : Input := ⟨b.image.order,b.image.header,b.image.programs,b.image.layout.program,b.image.dynamic.rows⟩
    readInput src = .ok s ∧ readInput dst = .ok (updated s) ∧ runtime src = .ok b.image.dynamic ∧
    runtime dst = .ok (filtered b.image.dynamic) ∧ SymbolRunpathChoice.Framed src dst [(base,width)] := by
  dsimp only
  let dst := leadOutput b g
  have sz : dst.size=src.size := FixedRootRemoval.emit_size ..
  have frame := fun i (h : i < b.image.layout.program.offset.val ∨
    b.image.layout.program.offset.val+(b.image.layout.program.fileSize.val-16) ≤ i) =>
      emit_frame src _ _ (by have := g.fits; omega) h
  have old := source_row_stages b
  have input := of_reads old.1 b.programsRead b.image.layout.programSelected old.2.1
  obtain ⟨hd,ps⟩ := headerTables input sz (GapInsertion.source_header_fits b) g.header g.pht frame
  have sourceDe := OrderedDynamicDecode.source_dynamic b
  have sourceFacts := decode_sound owners sourceDe
  have stopRead := FixedRootRemoval.emit_dynamic b first tail g.rows g.extent g.fits
    (b.image.layout.program.fileSize.val/16) (by rw [g.extent]; omega)
  have dy := dynamic_frame sz b.image.layout.programSelected old.2.1 stopRead
  have refs : references owners b.image.dynamic.rows = references owners tail := by
    have none : (registry owners).lookup first.1.val = none := by
      rcases g.path with path|path <;> rw [path] <;> decide
    simp [references,g.rows,rowReferences_eq,none]
  have pool := pool_frame sz sourceFacts.2.1 refs
  have surviving : b.image.dynamic.rows.filter retained = tail := by
    rcases g.path with path|path <;> simp [g.rows,retained,path,List.filter_eq_self.mpr g.unique]
  obtain ⟨_,mapped,mapRead,origin⟩ := decodePool_sound owners sourceFacts.2.1
  have fields := RoleCore.mapExtent_fields mapRead
  have texts (idx : Nat) : RoleCore.readText dst b.image.dynamic.pool.offset b.image.dynamic.pool.size idx =
      RoleCore.readText src b.image.dynamic.pool.offset b.image.dynamic.pool.size idx := by
    apply text_frame sz
    · rw [←origin,←fields.2]; exact mapped.fits
    · intro i
      apply frame
      rcases g.pool with apart|apart <;> have := i.isLt <;> omega
  have relation := List.rel_filter (p := retained) (q := fun e => retained e.row)
    (fun r e observed => by change retained r = true ↔ retained e.row = true; rw [(RoleCore.entry_sound observed).1])
    (List.mapM_eq_ok_iff_forall₂.mp sourceFacts.2.2)
  rw [surviving] at relation
  have entries : tail.mapM (decodeEntry dst b.image.dynamic.pool) = .ok (b.image.dynamic.entries.filter (retained ·.row)) := by
    apply List.mapM_eq_ok_iff_forall₂.mpr
    exact relation.imp (fun _ _ observed => by simpa only [decodeEntry,texts] using observed)
  have target : runtime dst = .ok (filtered b.image.dynamic) := by
    simp only [runtime,hd,ps,SharedDynamicFormat.decode,dy,pool,entries,filtered,surviving,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine ⟨input,input_of_runtime input hd ps rfl target,?_,target,sz,?_⟩
  · simp only [runtime,old.1,b.programsRead,SharedDynamicFormat.decode,sourceFacts.1,sourceFacts.2.1,sourceFacts.2.2,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · intro i outside
    exact frame i (outside (b.image.layout.program.offset.val,b.image.layout.program.fileSize.val-16) (by simp))
end ElfDenotation.CommonRemoval
