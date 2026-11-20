import SonameProjection
import VersionInputs

namespace Patchelf.Research.SonameVerdef.Runtime
open Elf ClassView StoredNeeded

structure Result (extent : Nat) (src : ByteArray) (ws : Words) where
  seen : ByteArray × Array (Nat × ByteArray)
  source : observe extent src = .ok seen
  target : observe extent (emit src ws) = .ok seen

private theorem poolOf {v : View} {bs role va len} (read : v.directStringRole bs origin coord missing = .ok role)
    (a : dynamicValue role.rows 5 coord missing = .ok va)
    (l : dynamicValue role.rows 10 coord missing = .ok len) : v.backing bs va len = .ok role.pool := by
  simp only [View.directStringRole,bind,Except.bind,pure,Except.pure] at read
  repeat' split at read <;> try contradiction
  cases read
  simp_all

def qualify (extent : Nat) (src : ByteArray) (v : View) (ws : Words) (vr : view src = .ok v)
    (r : Soname.RoleProjection v src ws (sonameRequest · text)) :
    Except String (Result extent src ws) := do
  let ⟨old,ho⟩ ← marked (v.directStringRole src origin coord missing)
  let ⟨poolVA,hp⟩ ← marked (dynamicValue old.rows 5 coord missing)
  let ⟨poolLen,hl⟩ ← marked (dynamicValue old.rows 10 coord missing)
  let ⟨defVA,hv⟩ ← marked (versionDefinitionTagValue old.rows 0x6ffffffc)
  let ⟨count,hc⟩ ← marked (versionDefinitionTagValue old.rows 0x6ffffffd)
  let ⟨pv,ep⟩ ← marked (dynamicValue r.role.rows 5 coord missing)
  let ⟨pl,el⟩ ← marked (dynamicValue r.role.rows 10 coord missing)
  let ⟨dv,ev⟩ ← marked (versionDefinitionTagValue r.role.rows 0x6ffffffc)
  let ⟨num,ec⟩ ← marked (versionDefinitionTagValue r.role.rows 0x6ffffffd)
  let ⟨same⟩ ← Soname.demand (pv = poolVA ∧ pl = poolLen ∧ dv = defVA ∧ num = count)
    "changed selected runtime version coordinates"
  let ⟨pool,ps⟩ ← marked (v.backing src poolVA poolLen)
  let ⟨tab,ts⟩ ← marked (v.backing src defVA extent)
  let ⟨lic⟩ ← Soname.demand (Licensed src ws [pool,tab]) "changed runtime version-definition bytes"
  let ⟨names,hn⟩ ← marked (definitionNames v.format (tab.bytes src) count ⟨pool.bytes src⟩)
  have p₁ := poolOf ho hp hl
  have p₂ := poolOf r.observed ep el
  have p₃ : (Except.ok pool : Except String _) = Except.ok r.role.pool := by simpa [same.1,same.2.1,Soname.backing v src ws r.frame,ps] using p₂
  have left := Except.ok.inj (ps.symm.trans p₁)
  have right := Except.ok.inj p₃
  return ⟨(tab.bytes src,names),by simp [observe,vr,r.sourceDirect,ho,hv,hc,ts,←left,hn,need,bind,Except.bind,pure,Except.pure],
    by simp [observe,r.targetView,r.direct,r.observed,ev,ec,same,Soname.backing v src ws r.frame,
      ts,emit_read lic (show tab ∈ [pool,tab] by simp),emit_read lic (show pool ∈ [pool,tab] by simp),←right,hn,need,bind,Except.bind,pure,Except.pure]⟩

#print axioms qualify
end Patchelf.Research.SonameVerdef.Runtime
