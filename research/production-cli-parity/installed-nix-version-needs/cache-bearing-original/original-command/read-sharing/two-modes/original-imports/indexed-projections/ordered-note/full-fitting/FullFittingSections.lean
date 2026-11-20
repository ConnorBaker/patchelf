import CacheModePlan
import EraseRoots
import FitSectionCounts

open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage.TwoMode

/-- Consume the original combined assignment license alongside the full-file
cache-erasure and fitting frames. No fitting phase is replayed on the full file. -/
theorem FullOutput.sectionRoots (q : FullOutput force src text pe dest files)
    (joined : Licensed src (q.a.f.plan.words ++ q.b.x.val) [])
    (held : Licensed src q.b.x.val [⟨40,8⟩]) (oldFmt : q.b.old.format = le64)
    (newFmt : q.b.v.format = le64) (req : NeedSource pe.elf src q.b.g.sh q.b.n)
    (quiet : ∀ h : q.b.n < q.b.old.sections.size, q.b.old.sections[q.b.n].kind ≠ 0x6ffffffe) :
    let ws := q.a.f.plan.words ++ q.b.x.val
    view (emit src ws) = .ok q.b.v ∧
    roots q.b.v (fun i => ResolutionCache.Projection.field src ws q.b.v.format q.b.v.format.sectionTable
      (q.b.v.shBase i) .info) = roots q.b.old (countAt q.b.old src) := by
  dsimp only
  have origins := q.b.sectionOrigins pe q.parseOriginal held oldFmt newFmt
  have after := q.noteWords.values.1
  rw [emit_join] at after
  have er := q.b.orderedRoots origins req (quiet _)
  simp only [← ResolutionCache.Projection.field_eq q.b.valid] at er
  exact ⟨after,(fit_section_roots src _ _ q.b.realize.2.1 q.shtFrame joined).trans
    er⟩

/-- The actual planner returns the original combined write license in its subtype. -/
theorem licensedBuild_sections (force : Bool) (producer : Phase force)
    (src text : ByteArray) (dest : String) (files : Array String) :
    match licensedBuild force producer src text dest files with
    | none => True
    | some result =>
      let q := result.val.2
      Licensed src q.b.x.val [⟨40,8⟩] → q.b.old.format = le64 → q.b.v.format = le64 →
      NeedSource result.val.1.elf src q.b.g.sh q.b.n →
      (∀ h : q.b.n < q.b.old.sections.size, q.b.old.sections[q.b.n].kind ≠ 0x6ffffffe) →
      (∀ r ∈ roots q.b.old (countAt q.b.old src),
        LiveRoot src (q.a.f.plan.words ++ q.b.x.val) q.b.old.format r) →
      let ws := q.a.f.plan.words ++ q.b.x.val
      view (emit src ws) = .ok q.b.v ∧
        ∃ c ds, sectionResult src ws q.b.old q.b.v result.property = .ok c ∧ c.val = .ok ds ∧
          PathVersionNeeds.sections src q.b.old = .ok ds ∧ PathVersionNeeds.sections (emit src ws) q.b.v = .ok ds := by
  split
  · trivial
  · rename_i result _
    dsimp only
    intro held oldFmt newFmt req quiet live
    obtain ⟨viewed,ordered⟩ := result.val.2.sectionRoots result.property held oldFmt newFmt req quiet
    exact ⟨viewed,sectionResult_source_total _ _ _ _ result.property (by simp [newFmt,oldFmt]) ordered live⟩
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.licensedBuild_sections
