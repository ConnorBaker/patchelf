import ProducedSections
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage.TwoMode

/-- The successful two-mode source planner suffices for the linked section observation,
given only the original section header, surviving references, and removed kind. -/
theorem normalSectionResult (built : licensedBuild force producer src text dest files = some p)
    (held : Licensed src p.val.2.b.x.val [⟨40,8⟩])
    (refs : NeedSource p.val.1.elf src p.val.2.b.g.sh p.val.2.b.n)
    (quiet : ∀ h : p.val.2.b.n < p.val.2.b.old.sections.size, p.val.2.b.old.sections[p.val.2.b.n].kind ≠ 0x6ffffffe) :
    let q := p.val.2
    let ws := q.a.f.plan.words ++ q.b.x.val
    view (emit src ws) = .ok q.b.v ∧ ∃ c ds,
      sectionResult src ws q.b.old q.b.v p.property = .ok c ∧ c.val = .ok ds ∧
      PathVersionNeeds.sections src q.b.old = .ok ds ∧ PathVersionNeeds.sections (emit src ws) q.b.v = .ok ds := by
  obtain ⟨old,new,live⟩ := licensedBuild_live built held refs quiet
  obtain ⟨opened,roots⟩ := p.val.2.sectionRoots p.property held old new refs quiet
  exact ⟨opened,sectionResult_source_total _ _ _ _ p.property (by simp [old,new]) roots live⟩

/-- At the actual public binder, a successful name-role acquisition already supplies
the two elected views. Only the runtime role and import continuation remains. -/
theorem normalSectionPrefix (built : licensedBuild force producer src text dest files = some p)
    (held : Licensed src p.val.2.b.x.val [⟨40,8⟩])
    (refs : NeedSource p.val.1.elf src p.val.2.b.g.sh p.val.2.b.n)
    (quiet : ∀ h : p.val.2.b.n < p.val.2.b.old.sections.size, p.val.2.b.old.sections[p.val.2.b.n].kind ≠ 0x6ffffffe)
    (original : pathNameSource src = .ok (some s))
    (reopened : pathNameSource (emit src (p.val.2.a.f.plan.words ++ p.val.2.b.x.val)) = .ok (some t)) :
    let ws := p.val.2.a.f.plan.words ++ p.val.2.b.x.val
    ∃ ds, ∃ before : PathVersionNeeds.sections src s.view = .ok ds,
      ∃ after : PathVersionNeeds.sections (emit src ws) t.view = .ok ds,
        CacheVersions.certifyWords src ws p.property s t = (do
          let cell ← VersionSupport.licensedCell src ws
          CacheVersions.readings src (emit src ws) s t ⟨ds,before,after⟩ (CacheVersions.enrollRole src ws s t cell)) := by
  obtain ⟨beforeFmt,afterFmt,live⟩ := licensedBuild_live built held refs quiet
  obtain ⟨opened,roots⟩ := p.val.2.sectionRoots p.property held beforeFmt afterFmt refs quiet
  have sv := Except.ok.inj ((FitRights.selectedView original).symm.trans p.val.2.b.source)
  have tv := Except.ok.inj ((FitRights.selectedView reopened).symm.trans opened)
  exact CacheVersions.certifyWords_source_prefix _ _ _ _ _ (by simp [sv,tv,beforeFmt,afterFmt])
    (by simpa only [sv,tv] using roots) (by simpa only [sv] using live)

end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.normalSectionResult
#print axioms CacheFitImage.TwoMode.normalSectionPrefix
