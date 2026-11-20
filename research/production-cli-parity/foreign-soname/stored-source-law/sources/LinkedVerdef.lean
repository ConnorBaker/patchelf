import SonameProjection
import Patchelf.Elf.VersionDefinitions

namespace Patchelf.Research.SonameVerdef.Linked
open Elf ClassView StoredNeeded

/-- The production section-rooted definition selector followed by its normal name interpreter. -/
def observe (bs : ByteArray) : Except String VersionDefinitions := do
  let v ← view bs
  let a ← v.linkedDefinitionArea bs
  a.denote v.format bs

structure Result (src : ByteArray) (ws : Words) where
  seen : VersionDefinitions
  source : observe src = .ok seen
  target : observe (emit src ws) = .ok seen

def qualify (src : ByteArray) (v : View) (ws : Words) (vr : view src = .ok v) :
    Except String (Result src ws) := do
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fmt⟩ ← Soname.demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent format"
  have eq : f = v.format := by cases f; cases h : v.format; simp_all
  let ⟨frame⟩ ← Soname.demand (Licensed src ws (MappedElection.support src v)) "changed section selector"
  let ⟨area,ha⟩ ← marked (v.linkedDefinitionArea src)
  let ⟨ix,hi⟩ ← marked (uniqueIndex v.sections (·.kind == 0x6ffffffd) "GNU version-definition section")
  let info := v.format.sectionTable.locate .info (v.shBase ix)
  let reads := [area.table,area.strings,info]
  let ⟨license⟩ ← Soname.demand (Licensed src ws reads) "changed linked version-definition support"
  let ⟨seen,read⟩ ← marked (area.denote v.format src)
  have fields : v.format.field (emit src ws) v.format.sectionTable (v.shBase ix) .info =
      v.format.field src v.format.sectionTable (v.shBase ix) .info :=
    DormantFrame.read_licensed _ _ reads license _ (by simp [reads,info]) v.format
  have selected : v.linkedDefinitionArea (emit src ws) = v.linkedDefinitionArea src := by
    simp only [View.linkedDefinitionArea,hi,Bind.bind,Except.bind,emit_size,fields]
  have denoted : area.denote v.format (emit src ws) = area.denote v.format src := by
    simp only [DefinitionArea.denote,emit_read license (show area.table ∈ reads by simp [reads]),
      emit_read license (show area.strings ∈ reads by simp [reads])]
  have tv := (MappedElection.selectors _ _ _ (eq ▸ hf) vr frame).1
  return ⟨seen,by simp only [observe,vr,ha,read,Bind.bind,Except.bind],
    by simp only [observe,tv,selected,ha,denoted,read,Bind.bind,Except.bind]⟩

#print axioms qualify
end Patchelf.Research.SonameVerdef.Linked
