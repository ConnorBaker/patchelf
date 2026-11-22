import ImageNames
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
namespace ImagePublic
open Moved.Requested
attribute [local instance] byteArrayLawfulBEq
deriving instance ReflBEq for PathNameMeaning

private theorem mark {x : Except String α} (h : x = .ok y) : marked x = .ok ⟨y,h⟩ := by cases h; rfl
private theorem denied {x : Except String α} (h : x = .error e) : marked x = .error e := by cases h; rfl
theorem checking (r : Moved.Image src) (role : hasRequestRole r.before raw=true) (seen : pathNameSource r.clean=.ok (some t))
    (n : Equations r.before t raw) (retained : retainChanged src r.clean=.ok ())
    :
    checkElected src r.before t raw true r.clean = (PathVersionNeeds.check src r.before r.clean t >>= fun _ => pure r.clean) ∧
      check src r.before raw true r.clean = (PathVersionNeeds.check src r.before r.clean t >>= fun _ => pure r.clean) := by
  have accepted : acceptElected src r.before t raw true r.clean = PathVersionNeeds.check src r.before r.clean t := by
    simp [acceptElected,role,n.requested,n.scalars,need,retained];rfl
  constructor
  · simp [checkElected,accepted]
  · cases later : PathVersionNeeds.check src r.before r.clean t with
    | error why =>
      simp [check,checkedCandidate,role,need,mark seen,denied (accepted.trans later),bind,Except.bind,pure,Except.pure,Except.map]
    | ok u =>
      cases u
      simp [check,checkedCandidate,role,need,mark seen,mark (accepted.trans later),bind,Except.bind,pure,Except.pure,Except.map]

theorem checked (r : Moved.Image src) (role : hasRequestRole r.before raw=true) (seen : pathNameSource r.clean=.ok (some t))
    (n : Equations r.before t raw) (retained : retainChanged src r.clean=.ok ())
    (ver : PathVersionNeeds.check src r.before r.clean t=.ok ()) :
    checkElected src r.before t raw true r.clean = .ok r.clean ∧
      check src r.before raw true r.clean = .ok r.clean := by
  simpa only [ver,bind,Except.bind,pure,Except.pure] using checking r role seen n retained

end ImagePublic
