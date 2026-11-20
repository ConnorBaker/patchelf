import OriginalGates
import PolicyAbsent
open Patchelf.Elf ClassView StoredNeeded MappedPathSet CacheFitImage.TwoMode
namespace PlainVersions

theorem sufficient (q : FullOutput force src text pe dest #[file])
    {pair : (s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource src=.ok (some s) ∧
      pathNameSource (emit src (q.a.f.words++q.b.x.val))=.ok (some t) ∧
      normalize t.meaning=setMeaning s.meaning text force ∧ policies t=policies s)}
    (given : Original q pair.1) :
    PathVersionNeeds.check src pair.1 (emit src (q.a.f.words++q.b.x.val)) pair.2.1=.ok () := by
  obtain ⟨old,fresh,_,policy⟩ := pair.2.2.down
  have ne := AbsentVersym.transfer old fresh policy (k:=0x6ffffffe) (by decide) (by decide)
    ((absentFacts _).mp given.needs)
  obtain ⟨before,after⟩ := AbsentVersym.both old fresh policy (slotFacts given.slots)
  exact pairCheck q given.header given.sections given.needs ((absentFacts _).mpr ne) before after
end PlainVersions
#print axioms PlainVersions.sufficient
