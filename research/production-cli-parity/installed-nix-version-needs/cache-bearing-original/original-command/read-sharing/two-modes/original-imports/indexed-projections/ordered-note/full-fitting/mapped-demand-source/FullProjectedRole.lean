import CheckRoleCells
import RoleAcquisition
open Patchelf.Elf ClassView StoredNeeded MappedRequirements CacheRoles CacheFitImage
namespace FitRights

/-- Use the original role and computed writes to acquire its emitted runtime
role. The successful certificate covers both the actual role and its demands. -/
def selected (plan : OriginalComparison.Source opts src text elf) (s : PathNameSource)
    (seen : pathNameSource src = .ok (some s)) (w : Nat × List PathNameRole) (hw : w ∈ s.worlds)
    (r : PathNameRole) (hr : r ∈ w.2) :
    Except String {answer : PathNameRole × List PathVersionNeeds.Demand //
      runtimeRole s.view (emit src plan.words) r.layers r.phtOrigin = .ok answer.1 ∧
      PathVersionNeeds.role src s.view r = .ok answer.2 ∧
      PathVersionNeeds.role (emit src plan.words) s.view answer.1 = .ok answer.2} := do
  let valid : Licensed src plan.words [] := ⟨plan.license.1,by simp⟩
  let p ← runtimeRead src plan.words valid s.view r.layers r.phtOrigin r.rows.size
  let u ← acquireRole p
  let ⟨ds,source,target⟩ ← certifyFitRole plan s seen w hw r hr u.val
  return ⟨(u.val,ds),u.property,source,target⟩

abbrev fullRole (q : TwoMode.FullOutput force src text pe dest files) :=
  selected q.a.f.plan

end FitRights
#print axioms FitRights.fullRole
