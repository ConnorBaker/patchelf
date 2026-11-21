import Runtime
import Reached

namespace RetagPackage
open ElfDenotation.FiniteNeed

/-- Resident-first iff for the enrolled, expanded, slash-free occurrence.
    The first directory's answer may be installed code or an external provider. -/
theorem provider_iff (c : Context Dir Nat) (refs : Array (Nat × ByteArray))
    (row : (refs.filter (·.1 == 1))[i]? = some r) (bare : (c.expandName r.2).data.contains 47 = false) :
    let x := c.expandName r.2
    let dirs := SelectedPath.search c.expand c.env c.fallback refs
    c.provider i refs = some (some y) ↔ c.resident x = some y ∨ (c.resident x = none ∧
      ∃ pre d post, dirs = pre ++ d :: post ∧ c.lookup x d = some y ∧ ∀ a ∈ pre, c.lookup x a = none) := by
  simp only [Context.provider,row,Option.map_some,Context.searchName,bare,Bool.false_eq_true,if_false]
  cases h : c.resident (c.expandName r.2) <;> simp [List.findSome?_eq_some_iff]

/-- Both actual callers select the same provider. No lookup or probe after the
    distinguished private file is constrained. Registration can canonicalize the raw identity. -/
theorem private_at_step (c : Context Dir Nat) (e : Env ByteArray Dir F)
    (refs : Array (Nat × ByteArray)) (m : Local ByteArray) (rs : List (Resident ByteArray))
    (row : (refs.filter (·.1 == 1))[i]? = some r) (x : ByteArray) (name : c.expandName r.2 = x)
    (bare : x.data.contains 47 = false) (expanded : e.expand r.2 = .ok x)
    (unloaded : c.resident x = none) (miss : resident x rs = none)
    (dirs : SelectedPath.search c.expand c.env c.fallback refs = pre ++ d :: post)
    (prepare : e.prepare m x = .ok (pre ++ d :: post)) (found : c.lookup x d = some target)
    (opened : e.probe d = .hit raw) (registered : register e x raw rs = (target,next))
    (earlier : ∀ a ∈ pre, c.lookup x a = none ∧ e.probe a = .continue) :
    c.provider i refs = some (some target) ∧ step e m rs r.2 = (.chosen target,next) := by
  constructor
  · apply (provider_iff c refs row (name ▸ bare)).mpr
    exact Or.inr ⟨name.symm ▸ unloaded,pre,d,post,dirs,name.symm ▸ found,
      fun a ha => name.symm ▸ (earlier a ha).1⟩
  · apply (step_first_iff e m rs expanded (fun _ => prepare) target next).mpr
    exact Or.inr ⟨miss,raw,⟨pre,d,post,rfl,opened,fun a ha => (earlier a ha).2⟩,registered⟩

end RetagPackage
