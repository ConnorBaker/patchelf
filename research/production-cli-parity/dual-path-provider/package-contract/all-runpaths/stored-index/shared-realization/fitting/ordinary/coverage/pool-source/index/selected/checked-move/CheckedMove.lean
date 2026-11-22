import QualifiedRoles
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace Moved.Requested
attribute [local instance] byteArrayLawfulBEq
deriving instance ReflBEq for PathNameMeaning

theorem checked (r : Moved.Result src raw) (seen : pathNameSource r.clean=.ok (some t))
    (n : Equations r.before t raw) (retained : retainChanged src r.clean=.ok ())
    (ver : PathVersionNeeds.check src r.before r.clean t=.ok ()) :
    checkElected src r.before t raw true r.clean = .ok r.clean ∧
      check src r.before raw true r.clean = .ok r.clean := by
  have elected : checkElected src r.before t raw true r.clean = .ok r.clean := by
    unfold checkElected
    simp only [Bool.false_eq_true,ite_false,present r,n.requested,n.scalars,beq_self_eq_true,need,ite_true,pure_bind]
    rw [retained]
    change (PathVersionNeeds.check src r.before r.clean t >>= fun _ => pure r.clean) = .ok r.clean
    rw [ver]
    rfl
  refine ⟨elected,?_⟩
  unfold check
  simp only [present r,need,ite_true,pure_bind,seen]
  exact elected

def validation (out : ByteArray) : E ByteArray := do
  let pe ← (parse out).mapError (fun err => (ValidateFailure.parseFailed err).message)
  let _ ← (validateImageSections out pe.elf).mapError (·.message)
  need ((ResolutionCache.cacheOwner out pe.elf).toOption == some none)
    "pool move requires emitted cache absence"
  return out

theorem caller (r : Moved.Result src raw) (orig : parse src=.ok pe)
    (passed : check src r.before raw true r.clean = .ok r.clean)
    (tail : (r.clean.size == src.size && r.clean.extract (FileTrailer.split src pe.elf).body.size r.clean.size ==
      src.extract (FileTrailer.split src pe.elf).body.size src.size) = true) :
    CLI.moveOrdinaryPool src pe.elf raw = validation r.clean := by
  obtain ⟨p,read,entry⟩ := r.reached
  rw [orig] at read
  cases read
  refine entry.trans ?_
  unfold afterCleanup
  simp only [passed,bind,Except.bind,tail,need,ite_true,pure,Except.pure]
  rfl
end Moved.Requested
