import TypedDynamicStage
import DynamicInput
import Spare
namespace Patchelf.Research.ProductionInsertion
open Elf Elf.ClassView SourceStage ProductionRemoval

namespace DynamicInput
variable {src : ByteArray} {s : String} {i : TypedInput src s} {force : Bool} {old : Array (Nat × Nat)}

theorem sameStop (d : DynamicInput i force old) :
    Decode.decodeDynEntry src (i.p.dynamic.pos+(old.size+1)*16) = i.stop := by
  have gate := d.spare
  rw [i.tables.nativeFormat] at gate
  rw [←d.count]
  exact (spare_rows _ _ _ gate).trans (i.terminal d.offset)

theorem finalTable (d : DynamicInput i force old) {mid : ByteArray} (run : i.before = .ok mid) :
    let sh := wireSection (i.after mid) i.h i.g.dynamic
    sh.offset.val = i.p.dynamic.pos ∧ sh.size.val = i.p.dynamic.len := by
  obtain ⟨other,stage,table⟩ := TypedTables.stage_tables i.v i.p src i.payload i.pool i.tables i.free i.fit
  rw [show originalStage i.v src i.p i.pool i.payload = .ok mid from run] at stage
  cases stage
  have hdr := payloadHeaders_of_tables table i.ds i.poolSize
  have apart := Ne.symm i.roles.distinct
  exact ⟨(by simpa only [if_neg apart,←d.offset] using hdr.offsets i.g.dynamic),
    (by simpa only [if_neg apart,←d.length] using hdr.sizes i.g.dynamic)⟩

/-- Actual original writes and the complete ordinary typed validator succeed
from original-file geometry, semantic roles and input/request resources alone. -/
theorem stage_valid (d : DynamicInput i force old) :
    ∃ mid, i.before = .ok mid ∧ validateBytes (i.after mid) = .ok () := by
  let pathTag : DynTag := if force then .rpath else .runpath
  have code : i.p.tag = pathTag.encodeU64.toNat := by
    rw [d.tag]; cases force <;> rfl
  obtain ⟨mid,run,_,result⟩ := TypedDynamic.original_decode i.v src i.p i.pool i.payload old
    i.pre pathTag i.tables.nativeFormat d.source i.free i.fit d.count (i.grounding d.offset)
    code (by cases force <;> decide) i.tables.fits d.clear
  refine ⟨mid,run,i.accepts force mid run ?_⟩
  obtain ⟨offset,length⟩ := d.finalTable run
  dsimp only
  rw [offset,length]
  rw [d.sameStop,d.oldSize,i.poolSize] at result
  exact result

theorem valid_after (d : DynamicInput i force old) {mid : ByteArray} (run : i.before = .ok mid) :
    validateBytes (i.after mid) = .ok () := by
  obtain ⟨other,equal,ok⟩ := d.stage_valid
  rw [run] at equal
  cases equal
  exact ok

end DynamicInput
end Patchelf.Research.ProductionInsertion
