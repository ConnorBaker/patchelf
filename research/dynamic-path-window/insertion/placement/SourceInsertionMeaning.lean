import SourceDynamicExtents
import InsertedDynamicMeaning
import RuntimeEntryMeaning
import StructuralReadback
namespace ElfDenotation.GapInsertion
open Growth Growth.FormatSpec ScalarDescriptionProbe LocalRoles RoleCore SharedFormat SharedDocument
open NameOnly.RuntimeCore DirectSpecification UsefulConstruction

open GapLoadDesired

/-- The same ELF-byte observation interprets the parsed input and the bytes computed
by insertion. Its requested action depends only on the old meaning, mode and text. -/
theorem construct_runtime_meaning
    (c : PlacementConditions true source before mode path rx rw relro dyn ri wi li di sym got ss ps) :
    let fields := sourceFields true source before mode path rx rw relro ri wi li di sym got ss ps
    let backing := sourceBacking true source before mode path rw relro wi li
    let poolSize := requestedPoolSize before mode path
    let rowAt := fun idx => before.image.header.phoff.val+idx*56
    keepsBytes source before.image.order fields 0 64 = true →
    (∀ item ∈ before.image.programs.zipIdx, ProgramColumnsCompatible source before.image.order
      (rowAt item.2) fields (loadColumns true (item.1.kind.val == 1))
      (loadDesired rw rx wi ri backing poolSize item)) →
    ProgramColumnsCompatible source before.image.order (rowAt di) fields (loadColumns true true)
      (dynamicDesired dyn rw backing (requestedDynamicSize before mode path)) →
    rx.address.val+rx.fileSize.val+poolSize ≤ 2^64 →
    ∃ target old, runtimeEntries source = .ok old ∧
      (DirectBoundary.readBoundary source >>= fun doc => constructReusing source doc mode path) = .ok target ∧
      runtimeEntries target = .ok (pathMeaning (some (mode,path)) old) := by
  intro fields backing poolSize rowAt kept compatible dynamic noWrap
  obtain ⟨target,built,_,header,programsRead,table,pool,poolMap,poolOffset⟩ :=
    construct_dynamic_reader c kept compatible dynamic noWrap
  obtain ⟨prepared,_,component,_,emitted,emits,rows,bytes⟩ := construct_payload_reads c
  have same : emitted = target := Except.ok.inj (emits.symm.trans built)
  subst emitted
  have size := prepared.property.pool_size
  change prepared.val.pool.bytes.size = requestedPoolSize before mode path at size
  obtain ⟨payload,read,meaning⟩ := decode_placed prepared.property component.toRenderedDynamic
    (table.trans rows) (extent := pool) (by
      change mapExtent target _ (rx.address.val+rx.fileSize.val) prepared.val.pool.bytes.size = .ok pool
      rw [size]; exact poolMap) rfl (by simpa only [poolOffset] using bytes)
  refine ⟨target,_,runtimeEntries_source before,by rw [before.readback]; exact built,?_⟩
  exact (runtimeEntries_of_reads header programsRead read).trans (congrArg Except.ok meaning)

end ElfDenotation.GapInsertion
