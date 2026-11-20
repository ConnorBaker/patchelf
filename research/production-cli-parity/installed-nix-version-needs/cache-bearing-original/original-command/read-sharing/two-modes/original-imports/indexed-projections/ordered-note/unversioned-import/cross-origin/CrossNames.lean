import CrossHash
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop
open Patchelf.Research Soname
namespace CacheRoles

/-- Whole table windows identify the same source storage; only the name words
and their actual first-NUL string supports are protected by sourceNames. -/
def crossNames (src : ByteArray) (ws : Words) (v u : View) (old fresh : List LoadPages)
    (f : Format) (addr len poolAddr poolLen : Nat) : Except String (PLift ((do
      let t ← v.runtimeBytes (some old) src addr len
      let p ← v.runtimeBytes (some old) src poolAddr poolLen
      StoredRunpath.names f t p) = (do
      let t ← u.runtimeBytes (some fresh) (emit src ws) addr len
      let p ← u.runtimeBytes (some fresh) (emit src ws) poolAddr poolLen
      StoredRunpath.names f t p))) := do
  if empty : len = 0 then
    let ⟨b,oldRead⟩ ← marked (v.runtimeBytes (some old) src addr 0)
    let ⟨c,newRead⟩ ← marked (u.runtimeBytes (some fresh) src addr 0)
    let ⟨_,oldPool⟩ ← marked (v.runtimeOrigin (some old) src poolAddr poolLen)
    let ⟨_,newPool⟩ ← marked (u.runtimeOrigin (some fresh) src poolAddr poolLen)
    return ⟨by
      subst len
      rw [runtimeEmpty,oldRead,newRead,emptyOutput oldRead,emptyOutput newRead,
        mappedBytes oldPool,mappedBytes ((sameOrigin u src ws ..).trans newPool)]
      simp [bind,Except.bind,StoredRunpath.names,pure,Except.pure,Array.mapM_eq_mapM_toList]⟩
  let ⟨table,tableOld⟩ ← marked (v.runtimeOrigin (some old) src addr len)
  let ⟨tableNext,tableNew⟩ ← marked (u.runtimeOrigin (some fresh) src addr len)
  let ⟨pool,poolOld⟩ ← marked (v.runtimeOrigin (some old) src poolAddr poolLen)
  let ⟨poolNext,poolNew⟩ ← marked (u.runtimeOrigin (some fresh) src poolAddr poolLen)
  let ⟨same⟩ ← demand (tableNext = table ∧ poolNext = pool) "name windows change physical owner"
  let ⟨kept⟩ ← sourceNames f src ws table pool
  return ⟨by
    rw [same.1] at tableNew
    rw [same.2] at poolNew
    rw [mappedBytes tableOld,mappedBytes poolOld,
      mappedBytes ((sameOrigin u src ws ..).trans tableNew),
      mappedBytes ((sameOrigin u src ws ..).trans poolNew)]
    exact kept.symm⟩
end CacheRoles
#print axioms CacheRoles.crossNames
