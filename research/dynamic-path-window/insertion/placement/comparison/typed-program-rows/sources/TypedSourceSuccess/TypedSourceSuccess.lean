import TypedGapInsertion
import GapInsertionSuccess
import ScalarProgramMeaning
namespace ElfDenotation.TypedGapInsertion
open Growth Growth.FormatSpec NameOnly.RuntimeCore GapInsertion SharedDocument ScheduleAudit SharedDefinitionProbe
open UsefulConstruction

theorem action_success
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    ∃ rows, GapProgramAction.rows rx rw relro ri wi li di
      (requestedPoolSize before mode path) (requestedDynamicSize before mode path)
      (sourceBacking reuse source before mode path rw relro wi li) before.image.programs = .ok rows := by
  let b := sourceBacking reuse source before mode path rw relro wi li
  have rxSize : rx.fileSize.val+requestedPoolSize before mode path < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*ri+32,rx.fileSize.val+requestedPoolSize before mode path) (by simp [patchesWithBacking])).1
  have rwOff : rw.offset.val-b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*wi+8,rw.offset.val-b) (by simp [patchesWithBacking,b])).1
  have rwVA : rw.address.val-b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*wi+16,rw.address.val-b) (by simp [patchesWithBacking,b])).1
  have rwPA : rw.physicalAddress.val-b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*wi+24,rw.physicalAddress.val-b) (by simp [patchesWithBacking,b])).1
  have rwFS : rw.fileSize.val+b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*wi+32,rw.fileSize.val+b) (by simp [patchesWithBacking,b])).1
  have rwMS : rw.memorySize.val+b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*wi+40,rw.memorySize.val+b) (by simp [patchesWithBacking,b])).1
  have rOff : relro.offset.val-b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*li+8,relro.offset.val-b) (by simp [patchesWithBacking,b])).1
  have rVA : relro.address.val-b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*li+16,relro.address.val-b) (by simp [patchesWithBacking,b])).1
  have rPA : relro.physicalAddress.val-b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*li+24,relro.physicalAddress.val-b) (by simp [patchesWithBacking,b])).1
  have rFS : relro.fileSize.val+b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*li+32,relro.fileSize.val+b) (by simp [patchesWithBacking,b])).1
  have rMS : relro.memorySize.val+b < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*li+40,relro.memorySize.val+b) (by simp [patchesWithBacking,b])).1
  have dynSize : requestedDynamicSize before mode path < 256^8 := (c.scalarResources (before.image.header.phoff.val+56*di+32,requestedDynamicSize before mode path) (by simp [patchesWithBacking])).1
  unfold GapProgramAction.rows
  apply List.exists_mapM_eq_ok_iff.mpr
  rintro ⟨p,i⟩ _
  by_cases hd : i = di <;> by_cases hl : i = li <;> by_cases hw : i = wi <;> by_cases hr : i = ri
  all_goals simp_all [GapProgramAction.row,GapProgramAction.word,boundedWord,b,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem extra_success
    (c : PlacementConditions reuse source before mode path rx rw relro dyn ri wi li di sym got ss ps)
    (prepared : {edited : Edited // PreparedPathMeaning before (some (mode,path)) edited}) :
    ∃ typed pht, GapProgramAction.rows rx rw relro ri wi li di prepared.val.pool.bytes.size
      ((prepared.val.dynamicPlans.length+1)*16)
      (backingFor reuse source before.image rw relro wi li ((prepared.val.dynamicPlans.length+1)*16))
      before.image.programs = .ok typed ∧
      rowDemands source.size before.image.order (program .elf64) before.image.header.phoff.val
        (typed.map (programValuesEquiv .elf64).symm) = .ok pht := by
  have poolSize := prepared.property.pool_size
  have dynSize : (prepared.val.dynamicPlans.length+1)*16 = requestedDynamicSize before mode path := by
    rw [prepared.property.count]; rfl
  obtain ⟨typed,typedEq⟩ := action_success c
  have count : typed.length = before.image.programs.length := by
    have lengths := (List.mapM_eq_ok_iff_forall₂.mp typedEq).length_eq
    simpa only [GapProgramAction.rows,List.length_zipIdx] using lengths.symm
  obtain ⟨pht,phtEq⟩ := rowDemands_success source.size before.image.order (program .elf64)
    before.image.header.phoff.val (typed.map (programValuesEquiv .elf64).symm) (by
      have fit := ProgramTableMeaning.runtime_table_fits (source_row_stages before).1
      change before.image.header.phoff.val + (typed.map (programValuesEquiv .elf64).symm).length*56 ≤ source.size
      simpa only [List.length_map,count,← source_program_count before] using fit)
  refine ⟨typed,pht,?_,phtEq⟩
  simpa only [poolSize,dynSize,sourceBacking,requestedPoolSize] using typedEq
end ElfDenotation.TypedGapInsertion
