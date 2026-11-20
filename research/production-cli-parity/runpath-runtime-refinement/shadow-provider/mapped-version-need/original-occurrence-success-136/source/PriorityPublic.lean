import Ranges

namespace VersionWord.Joint
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.NeededReplacement

theorem accepted (o : Owner src) (prior : CacheWinners src pairs o.source)
    (original : interpret src = .ok obs)
    (two : effectivePairs pairs o.source.dependencies = a::b::rest)
    (joint : replaceStoredOccurrences src pairs o.source obs = .ok (emit src ws))
    (license : Licensed src ws prior.spans) (page : Nat) :
    ∃ out, foreignReplaceWithSpelling src pairs page = .ok out ∧
      MappedRequirements.checkElected (some o.source) out pairs = .ok () ∧
      interpret out = .ok (obs.1.map (action pairs),obs.2) ∧ retainForeignOperands src out = .ok () ∧
      (noRuntimeCache out.size).run out = .ok ((),prior.spans) := by
  obtain ⟨out,result,role,linked,keep⟩ := choose_joint o.elected prior.original original two joint page
  let cached := fun out : ByteArray => (noRuntimeCache out.size).run out = .ok ((),prior.spans)
  obtain ⟨also,same,safe⟩ := choose_realization cached o.elected prior.original original two joint
    (fun _ h => prior.earlier h) (cache_at prior.original license) page
  rw [result] at same
  cases same
  exact ⟨out,result,role,linked,keep,safe⟩

end VersionWord.Joint
