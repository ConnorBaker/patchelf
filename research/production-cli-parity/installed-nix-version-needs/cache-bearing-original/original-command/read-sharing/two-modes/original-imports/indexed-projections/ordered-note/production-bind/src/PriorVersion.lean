import VersionCheck
open Patchelf.Elf ClassView StoredNeeded
namespace CacheVersions

private theorem markedOK (h : e = Except.ok x) : marked e = .ok ⟨x,h⟩ := by cases h; rfl

theorem versionBind_le (k : PathVersionNeeds.check src s (emit src ws) t = .ok () → Except String α)
    (h : (do let r ← certifyWords src ws valid s t; k r.check) = .ok result) :
    (do let ⟨(),yes⟩ ← marked (PathVersionNeeds.check src s (emit src ws) t); k yes) = .ok result := by
  cases eq : certifyWords src ws valid s t with
  | error msg => simp [eq,bind,Except.bind] at h
  | ok r =>
    have ok := r.check
    simp only [eq,bind,Except.bind] at h
    rw [markedOK ok]
    exact h

end CacheVersions
#print axioms CacheVersions.versionBind_le
