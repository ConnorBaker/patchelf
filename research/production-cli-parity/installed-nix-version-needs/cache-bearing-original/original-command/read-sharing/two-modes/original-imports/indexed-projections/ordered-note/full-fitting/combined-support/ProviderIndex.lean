import ProducedSections

open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage.TwoMode

/-- A duplicate-spelling retarget cannot be emitted at a reached original provider
word by this fitting policy on its proved section domain. -/
theorem providerIndex_unchanged (built : licensedBuild force producer src text dest files = some p)
    (held : Licensed src p.val.2.b.x.val [⟨40,8⟩])
    (refs : NeedSource p.val.1.elf src p.val.2.b.g.sh p.val.2.b.n)
    (quiet : ∀ h : p.val.2.b.n < p.val.2.b.old.sections.size,
      p.val.2.b.old.sections[p.val.2.b.n].kind ≠ 0x6ffffffe)
    (root : r ∈ roots p.val.2.b.old (countAt p.val.2.b.old src))
    (walk : (versions p.val.2.b.old.format r.area r.area.pos r.count).run src = .ok (words,trace))
    (member : w ∈ words) :
    let q := p.val.2
    q.b.old.format.read (emit src (q.a.f.plan.words ++ q.b.x.val)) w.pos w.len =
      q.b.old.format.read src w.pos w.len := by
  obtain ⟨_,_,live⟩ := licensedBuild_live built held refs quiet
  obtain ⟨_,_,_,_,_,_,read,_,each⟩ := live r root
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (read.symm.trans walk))
  exact VersionSupport.scalar (each w member).1 _

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.providerIndex_unchanged
