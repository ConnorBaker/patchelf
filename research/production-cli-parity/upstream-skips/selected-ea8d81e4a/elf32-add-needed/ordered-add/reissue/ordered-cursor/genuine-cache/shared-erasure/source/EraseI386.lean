import PerOriginNotes
import GnuRetained
open Patchelf Elf ClassView StoredNeeded I386Image CacheRemoval
namespace CacheRetry
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
/-- All premises derive from the original file and its two DYNAMIC assignments. -/
def erasure (src name : ByteArray) :
    Except String {x : Physical src //
      eraseDedicatedCacheAfter src (emit src x.dep) true=.ok (emit src (x.cache.val.words++x.dep)) ∧
      ∃ old : RoleNotes, roleNotes src=.ok old ∧ roleNotes (emit src (x.cache.val.words++x.dep))=.ok
        (old.map fun (p,rs) => (p,rs.map withoutCache))} := do
  let x ← physical src name
  let ⟨v,_⟩ ← marked (view src)
  let ⟨original,old⟩ ← marked (retainedNotes src)
  let ⟨roles⟩ ← retainedGnu src x.cache.val x.dep
  let ⟨rs,ro,rn⟩ ← noteRoles src (x.cache.val.words++x.dep) v.format
  let ⟨overwrite,licence⟩ ← overwriteResources src x.cache x.dep
  return ⟨x,by
    obtain ⟨ss,absent⟩ := x.absent
    unfold eraseDedicatedCacheAfter
    rw [x.sourcePlan]
    dsimp only [bind,Except.bind]
    rw [overwrite]
    simp only [need,if_true,decide_eq_true licence]
    rw [scheduled,emit_size,absent]; dsimp only [bind,Except.bind]
    rw [x.notes,old]; dsimp only [bind,Except.bind]
    rw [beq_self_eq_true]; simp only [if_true]
    rw [scheduled] at roles
    rw [roles]; rfl,⟨rs,ro,rn⟩⟩
end CacheRetry
#print axioms CacheRetry.erasure
