import VersionPairs
import ImportReadBatch
import CacheNeed
import ErasedVersionSections
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds VersionSupport
open ResolutionCache ResolutionCache.Phases Patchelf.Research.Soname
namespace CacheVersions

def enrollRole (src : ByteArray) (ws : Words) (s t : PathNameSource)
    (cell : ∀ z, Except String (PLift (physical src ws z))) (x y : PathNameRole) :
    Except String (RolePair src (emit src ws) s t x y) := do
  let ⟨needEq⟩ ← CacheRoles.keepNeed src ws s.view t.view x y
  let ⟨formatFields⟩ ← demand (t.view.format.wide = s.view.format.wide ∧
    t.view.format.msb = s.view.format.msb) "changed version format"
  have fmt : t.view.format = s.view.format := by
    cases h : t.view.format; cases j : s.view.format; simp_all
  let ⟨names⟩ ← demand (y.symbols = x.symbols) "changed relocation symbol names"
  let ⟨uses⟩ ← demand (y.uses = x.uses) "changed relocation uses"
  let ⟨coords⟩ ← demand (roots y = roots x) "changed symbol or VERSYM roots"
  let ⟨tags⟩ ← demand (defRoots y = defRoots x) "changed local version roots"
  let ⟨bindingEq⟩ ← CacheRoles.keepImports src ws s.view t.view x y fmt names uses coords tags
    (CacheRoles.importReadBatch src ws s.view t.view x y cell)
  let ⟨d,original⟩ ← marked (role src s.view x)
  let ⟨b,originalBindings⟩ ← marked (roleImports src s.view x d)
  return ⟨d,original,needEq.trans original,b,originalBindings,(bindingEq d).trans originalBindings⟩

def certify (a : Ready src e) (s t : PathNameSource)
    (originalView : s.view = a.old) (projectedView : t.view = a.v) :
    Except String (Readings src (emit src a.x.val) s t) := do
  let ⟨same⟩ ← CacheRoles.keepVersionSections a
  let ⟨d,old⟩ ← marked (sections src a.old)
  let cell ← licensedCell src a.x.val
  readings src (emit src a.x.val) s t
    ⟨d,originalView ▸ old,projectedView ▸ same.trans old⟩
    (enrollRole src a.x.val s t cell)

#print axioms certify
end CacheVersions
