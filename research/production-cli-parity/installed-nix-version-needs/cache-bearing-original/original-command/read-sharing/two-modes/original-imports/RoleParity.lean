import VersionEnrollment
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds VersionSupport
open ResolutionCache ResolutionCache.Phases Patchelf.Research.Soname
namespace CacheVersions

private def originalReadback (src : ByteArray) (ws : Words) (s t : PathNameSource)
    (cell : ∀ z, Except String (PLift (physical src ws z))) (x y : PathNameRole) :
    Except String (RolePair src (emit src ws) s t x y) := do
  let ⟨d,original,fresh⟩ ← CacheRoles.keepNeed src ws s.view t.view x y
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
  let ⟨b,hit⟩ ← marked (roleImports src s.view x d)
  return ⟨d,original,fresh,⟨b,hit,(bindingEq.1 d).trans hit⟩⟩

private theorem mark_success {r : Except String α} (h : r = .ok x) :
    marked r = .ok ⟨x,h⟩ := by cases h; rfl

private theorem bind_same (m : Except String α) {f g : α → Except String β}
    (h : ∀ a, f a = g a) : (m >>= f) = (m >>= g) := congrArg (m >>= ·) (funext h)

theorem source_skip_eq_readback (src : ByteArray) (ws : Words) (s t : PathNameSource)
    (cell : ∀ z, Except String (PLift (physical src ws z))) (x y : PathNameRole) :
    enrollRole src ws s t cell x y = originalReadback src ws s t cell x y := by
  unfold enrollRole originalReadback
  apply bind_same
  rintro ⟨d,old,fresh⟩
  repeat' (apply bind_same; rintro ⟨h⟩)
  dsimp only
  split
  · rename_i valid
    obtain ⟨b,hit⟩ := h.2 valid.1 valid.2 d
    rw [mark_success hit]
    rfl
  · rfl

end CacheVersions
#print axioms CacheVersions.source_skip_eq_readback
