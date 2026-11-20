import RemainingVersion
import NormalSectionPrefix
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles MappedPathSet
namespace CacheFitImage.TwoMode

private theorem marked_eq {a b : Except String Unit} (eqn : a = b) (k : a = .ok () → Except String α) :
    (do let ⟨(),yes⟩ ← marked a; k yes) = (do let ⟨(),yes⟩ ← marked b; k (eqn.trans yes)) := by
  subst b
  rfl

/-- The previously acquired name pair carries the two successful elections. The continuation
may depend on the evidence passed to publication. Earlier occurrence and cache gates stay in place. -/
theorem normalVersionBind (built : licensedBuild force producer src text dest files = some p)
    (held : Licensed src p.val.2.b.x.val [⟨40,8⟩])
    (refs : NeedSource p.val.1.elf src p.val.2.b.g.sh p.val.2.b.n)
    (quiet : ∀ h : p.val.2.b.n < p.val.2.b.old.sections.size, p.val.2.b.old.sections[p.val.2.b.n].kind ≠ 0x6ffffffe)
    {extra : PathNameSource → PathNameSource → Prop}
    (chosen : (s : PathNameSource) × (t : PathNameSource) × PLift
      (pathNameSource src = .ok (some s) ∧
       pathNameSource (emit src (p.val.2.a.f.plan.words ++ p.val.2.b.x.val)) = .ok (some t) ∧ extra s t)) :
    let out := emit src (p.val.2.a.f.plan.words ++ p.val.2.b.x.val)
    let s := chosen.1
    let t := chosen.2.1
    ∃ eqn : PathVersionNeeds.check src s out t = CacheVersions.runtimeCheck src s out t,
      ∀ (k : PathVersionNeeds.check src s out t = .ok () → Except String α),
        (do let ⟨(),yes⟩ ← marked (PathVersionNeeds.check src s out t); k yes) =
        (do let ⟨(),yes⟩ ← marked (CacheVersions.runtimeCheck src s out t); k (eqn.trans yes)) := by
  rcases chosen with ⟨s,t,⟨old,fresh,_⟩⟩
  obtain ⟨opened,_,_,_,_,left,right⟩ := normalSectionResult built held refs quiet
  have sv := Except.ok.inj ((FitRights.selectedView old).symm.trans p.val.2.b.source)
  have tv := Except.ok.inj ((FitRights.selectedView fresh).symm.trans opened)
  have eqn := CacheVersions.check_runtime (by simpa only [sv] using left : PathVersionNeeds.sections src s.view = _)
    (by simpa only [tv] using right : PathVersionNeeds.sections _ t.view = _)
  exact ⟨eqn,marked_eq eqn⟩

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.normalVersionBind
