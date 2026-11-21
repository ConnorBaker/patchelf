import RoleInclusion
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage.TwoMode.PresentRoles
attribute [local irreducible] needRows CacheRoleMode.selectSchedulesMode sourceModePairAt emit crossSourceFixed pathNameSource

theorem oldRolesRefuse {force src text pe dest file s}
    (read : pathNameSource src = .ok (some s)) (present : (needRows s).all (fun w => w.2.all Array.isEmpty)=false)
    (q : FullOutput force src text pe dest #[file]) (valid : Licensed src (q.a.f.words++q.b.x.val) []) (table z) :
    deriveRoles q valid table ≠ .ok z := by
  unfold deriveRoles
  cases ec : crossSourceFixed q.b with
  | error why => intro bad; cases bad
  | ok c =>
    intro pass
    have empty := ((pair_iff q c valid _ table z).mp pass).2
    have same := Option.some.inj (Except.ok.inj (c.oldRead.symm.trans read))
    rw [same,present] at empty
    cases empty

private theorem noBind (x : Except ε α) (f : α → Except ε β) (z : β) (empty : ∀ a, x ≠ .ok a) : (x >>= f) ≠ .ok z := by
  cases eqn : x with
  | error _ => intro h; cases h
  | ok a => exact (empty a eqn).elim

theorem oldCommandRefuses {s} (read : pathNameSource src = .ok (some s))
    (present : (needRows s).all (fun w => w.2.all Array.isEmpty)=false)
    (force : Bool) (text dest file : String) (version) (z) :
    proveOriginal force src text dest file (fun q valid table => deriveRoles q valid table) version ≠ .ok z := by
  unfold proveOriginal
  split
  · rename_i pe q valid planned _
    apply noBind
    exact oldRolesRefuse read present q valid _
  · intro bad; cases bad
end CacheFitImage.TwoMode.PresentRoles
#print axioms CacheFitImage.TwoMode.PresentRoles.oldCommandRefuses
