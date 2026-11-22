import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf ClassView CLI
namespace ReachedComparison
attribute [local irreducible] pathNameSource pathlessMemory memorySamePath separateDebugPath PathOccurrences.roleGoal

theorem removeRegistered (h : removalEvidence b = .ok (.registered (some s))) :
    pathNameSource b = .ok (some s) := by
  unfold removalEvidence at h
  split at h
  · rename_i original found; cases h; exact found
  · split at h
    · cases h
    · split at h <;> cases h

theorem setRegistered (h : PathOccurrences.evidence b raw force = .ok (.registered (some s))) :
    pathNameSource b = .ok (some s) := by
  unfold PathOccurrences.evidence at h
  split at h
  · simp only [pure_bind] at h
    split at h
    · cases h
    · split at h <;> cases h
  · rename_i original found
    simp only [pure_bind] at h
    split at h
    · cases h
    · cases h; exact found

theorem renameAtOriginal (h : pathNameSource b = .ok (some s)) :
    renameNamesGoal b before after = (some <$> renameNamesAt b s before after) := by
  simp only [renameNamesGoal,h]
  rfl

private theorem bindOK {v : Except String α} {k : α → Except String β}
    (h : v >>= k = .ok y) : ∃ x, v = .ok x ∧ k x = .ok y := by
  cases v with
  | error e => contradiction
  | ok x => exact ⟨x,rfl,h⟩

theorem unchangedSymbols (h : PathOccurrences.goal b s raw force = .ok m) :
    m.symbols = s.meaning.symbols := by
  unfold PathOccurrences.goal at h
  split at h
  · cases h; rfl
  · simp only [pure_bind] at h
    obtain ⟨_,_,rest⟩ := bindOK h
    obtain ⟨_,_,result⟩ := bindOK rest
    cases result; rfl

theorem checkSame (q : Unit → {x // x = PathOccurrences.goal b s raw force}) :
    PathOccurrences.check b s raw force out q = PathOccurrences.check b s raw force out := by
  have eq : q = fun _ => ⟨PathOccurrences.goal b s raw force,rfl⟩ := by
    funext u
    exact Subtype.ext (q u).property
  rw [eq]

end ReachedComparison
