import Patchelf.CLI.Flags
open Std.Do
open Patchelf.Elf Patchelf.Elf.StoredNeeded Patchelf.CLI
namespace VersionWord.Joint
attribute [local irreducible] noRuntimeCache

/-- The same public choice either retains the original candidate or certifies the source-derived spelling. -/
theorem publishable {src raw alt : ByteArray} {fallback : Unit → Except String ByteArray}
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (source : (noRuntimeCache src.size).run src = .ok ((),ss))
    (good : (noRuntimeCache alt.size).run alt = .ok ((),ds)) (other : fallback () = .ok alt) :
    ∃ out, cachePublication src raw fallback = .ok out ∧ (out = raw ∨ out = alt) ∧
      ∃ spans, (noRuntimeCache out.size).run out = .ok ((),spans) := by
  apply Std.Do.Except.of_wp_eq (prog := cachePublication src raw fallback) rfl fun result =>
    ∃ out, result = .ok out ∧ (out = raw ∨ out = alt) ∧
      ∃ spans, (noRuntimeCache out.size).run out = .ok ((),spans)
  set_option mvcgen.warning false in
    mvcgen [cachePublication]
  · rw [source]
    cases h : (noRuntimeCache raw.size).run raw with
    | ok value =>
      obtain ⟨⟨⟩,spans⟩ := value
      exact ⟨raw,rfl,.inl rfl,_,h⟩
    | error e =>
      simp only [other,good]
      exact ⟨alt,rfl,.inr rfl,_,good⟩
  · rename_i unchanged
    have h : (src == raw) = true := by simpa [foreign,bne] using unchanged
    have eq : src = raw := congrArg ByteArray.mk (eq_of_beq (a:=src.data) (b:=raw.data) h)
    exact ⟨raw,rfl,.inl rfl,_,eq ▸ source⟩
end VersionWord.Joint
