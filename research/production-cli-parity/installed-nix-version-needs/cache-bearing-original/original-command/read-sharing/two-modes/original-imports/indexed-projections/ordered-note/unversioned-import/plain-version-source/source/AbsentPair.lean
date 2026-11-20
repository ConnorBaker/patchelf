import AbsentSections
import EmptyReadings
open Patchelf.Elf ClassView StoredNeeded MappedPathSet CacheRoles ResolutionCache.Phases
open CacheFitImage.TwoMode
namespace PlainVersions

theorem pairCheck (q : FullOutput force src text pe dest #[file])
    {pair : (s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
      pathNameSource (emit src (q.a.f.words++q.b.x.val))=.ok (some t) ∧
      normalize t.meaning=setMeaning s.meaning text force ∧ policies t=policies s)}
    (held : Licensed src q.b.x.val [⟨40,8⟩])
    (linked : NoSections pair.1.view) (absent : noNeed pair.1=true)
    (fresh : noNeed pair.2.1=true) (orig : NoUses pair.1) (emitted : NoUses pair.2.1) :
    PathVersionNeeds.check src pair.1 (emit src (q.a.f.words++q.b.x.val)) pair.2.1 = .ok () := by
  obtain ⟨left,right⟩ := sectionPair q held pair.2.2.down.1 pair.2.2.down.2.1 linked
  exact check left right pair.2.2.down.2.2.2.symm absent fresh orig emitted
end PlainVersions
#print axioms PlainVersions.pairCheck
