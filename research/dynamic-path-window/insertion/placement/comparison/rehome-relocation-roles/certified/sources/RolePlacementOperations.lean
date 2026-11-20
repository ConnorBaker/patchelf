import RehomeQueryAdmission
import RemoveQueryAdmission

namespace ElfDenotation.RolePlacementOperations
open Growth LocalRoles RoleCore RelocationNames
local instance : QueryPolicy := aarch64Names

def Preserved (src dst : Buffer) : Prop := geometry dst = geometry src ∧
  ∃ value, RelocationNames.observe src = .ok value ∧ RelocationNames.observe dst = .ok value

/-- Keep the actual previous public result, and strengthen its existing effect
with source-qualified relocation row and consulted-name observations. -/
def rehome (src : Buffer) (text : Text) :
    Except String {r : _ // ∃ yes, TypedGapInsertion.realize src (some (.runpath,text)) = .ok yes ∧
      r = yes.val ∧ Preserved src r} := do
  let h ← qualifyRehome true src text
  let result ← MonadAttach.attach (TypedGapInsertion.realize src (some (.runpath,text)))
  return ⟨result.val.val,by
    obtain ⟨r,run,geo,names⟩ := h.down
    cases Except.ok.inj (run.symm.trans result.property)
    exact ⟨_,result.property,rfl,geo,names rfl⟩⟩

def remove (src : Buffer) :
    Except String {r : StableRemoval.Result src // Preserved src r.target} := do
  let h ← qualifyRemove src
  let result ← MonadAttach.attach (StableRemoval.remove src)
  return ⟨result.val,by
    obtain ⟨r,run,geo,names⟩ := h.down
    cases Except.ok.inj (run.symm.trans result.property)
    exact ⟨geo,names⟩⟩
theorem rehome_admitted (accepted : qualifyRehome true src text = .ok evidence) :
    (rehome src text).isOk = true := by
  obtain ⟨result,run,_,_⟩ := evidence.down
  simp only [rehome,accepted,SharedLoadGeometry.attach_ok _ run,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem remove_admitted (accepted : qualifyRemove src = .ok evidence) :
    (remove src).isOk = true := by
  obtain ⟨result,run,_⟩ := evidence.down
  simp only [remove,accepted,SharedLoadGeometry.attach_ok _ run,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl
end ElfDenotation.RolePlacementOperations
