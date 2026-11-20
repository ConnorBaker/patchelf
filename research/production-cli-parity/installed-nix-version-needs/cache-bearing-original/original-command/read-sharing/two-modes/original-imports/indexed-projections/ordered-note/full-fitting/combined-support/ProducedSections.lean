import FitRoleFormat
import JoiningLive
import FittingLive
import LinkedLive
import LicensedVersionRead
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage.TwoMode

private theorem eraseWindow (hs : HasBodyReads (a : Ready body e)) :
    ∀ r ∈ roots a.v (countAt a.v (emit body a.x.val)), ∃ pool,
      r.linked = some (3,pool) ∧ Licensed body a.x.val [pool] ∧ LiveRoot body a.x.val a.v.format r := by
  obtain ⟨role,_,_,ok⟩ := hs
  have cover := linkedVersionSpans_live ok
  rw [role.property.2] at cover
  unfold countAt
  simp only [ResolutionCache.Projection.field_eq a.valid]
  exact cover

theorem licensedBuild_live (built : licensedBuild force producer src text dest files = some p)
    (held : Licensed src p.val.2.b.x.val [⟨40,8⟩])
    (req : NeedSource p.val.1.elf src p.val.2.b.g.sh p.val.2.b.n)
    (quiet : ∀ h : p.val.2.b.n < p.val.2.b.old.sections.size, p.val.2.b.old.sections[p.val.2.b.n].kind ≠ 0x6ffffffe) :
    let q := p.val.2
    q.b.old.format = le64 ∧ q.b.v.format = le64 ∧
    ∀ r ∈ roots q.b.old (countAt q.b.old src), LiveRoot src (q.a.f.plan.words ++ q.b.x.val) q.b.old.format r := by
  let q := p.val.2
  obtain ⟨⟨s,srcSeen⟩,got⟩ := licensedBuild_reads built
  obtain ⟨r0,_,_⟩ := (show HasBodyReads q.a.a from got)
  have oldFmt := roleFormat srcSeen q.b.source
  have cleanFmt := roleFormat r0.property.1 q.a.a.realize.2.1
  have pre := erasedPrefix q.a.a.valid
  rw [← q.words] at pre
  have small := q.a.a.realize.2.1
  rw [← q.words] at small
  have newFmt := (prefixFormat pre q.a.a.enough small q.b.realize.2.1).symm.trans cleanFmt
  have rootsEq := q.fittingRoots held oldFmt newFmt req quiet
  refine ⟨oldFmt,newFmt,?_⟩
  intro r hr
  have present : r ∈ roots q.a.a.v (countAt q.a.a.v (emit (FileTrailer.split src p.val.1.elf).body q.a.a.x.val)) := by rw [rootsEq.2]; exact hr
  have before := eraseWindow got
  have after := q.liveFitting r present
  have erased := before r present
  change LiveRoot src (q.a.f.plan.words ++ q.b.x.val) q.b.old.format r
  rw [←rootsEq.1,q.words]
  have full : Licensed src q.a.a.x.val [] := by rw [← q.words]; exact q.b.valid
  have both : Licensed src (q.a.f.plan.words ++ q.a.a.x.val) [] := Eq.mp (congrArg (fun x => Licensed src (q.a.f.plan.words ++ x) []) q.words) p.property
  exact fittingLive both full q.a.a.valid erased after

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.licensedBuild_live
