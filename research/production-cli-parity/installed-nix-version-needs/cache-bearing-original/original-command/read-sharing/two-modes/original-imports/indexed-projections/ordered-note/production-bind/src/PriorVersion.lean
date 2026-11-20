import VersionCheck
open Patchelf.Elf ClassView StoredNeeded
namespace CacheVersions

/-- Subsequent successes and errors agree whenever the historical version bind succeeds. -/
theorem versionContinuation_eq (k : PathVersionNeeds.check src s (emit src ws) t = .ok () → Except String α)
    (old : certifyWords src ws valid s t = .ok r) :
    (do let got ← certifyWords src ws valid s t; k got.check) =
    (do let ⟨(),yes⟩ ← marked (PathVersionNeeds.check src s (emit src ws) t); k yes) := by
  have markedOK {e : Except String Unit} (h : e = .ok ()) : marked e = .ok ⟨(),h⟩ := by cases h; rfl
  rw [old, markedOK r.check]
  rfl

theorem versionBind_le (k : PathVersionNeeds.check src s (emit src ws) t = .ok () → Except String α)
    (h : (do let r ← certifyWords src ws valid s t; k r.check) = .ok result) :
    (do let ⟨(),yes⟩ ← marked (PathVersionNeeds.check src s (emit src ws) t); k yes) = .ok result := by
  cases eq : certifyWords src ws valid s t with
  | error msg => simp [eq,bind,Except.bind] at h
  | ok r => rwa [← versionContinuation_eq k eq]

end CacheVersions
#print axioms CacheVersions.versionBind_le
#print axioms CacheVersions.versionContinuation_eq
