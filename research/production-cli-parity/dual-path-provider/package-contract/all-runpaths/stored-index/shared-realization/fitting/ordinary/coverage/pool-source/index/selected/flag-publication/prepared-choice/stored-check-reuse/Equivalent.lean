module
public import Compact
public import CheckedChoice
@[expose] public section
open Patchelf Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView MappedPathSet
namespace StoredCompact

theorem storedMode_eq (src text e force) : storedMode? src text e force = storedMode src text e force := by
  cases plain : text.data.contains 0 with
  | true => simp only [storedMode?,storedMode,plain,Bool.not_true,Bool.and_false]; rfl
  | false =>
    simp only [storedMode?,storedMode]
    cases seen : pathNameSource src with
    | error _ => rfl
    | ok roles =>
      cases roles with
      | none => rfl
      | some s =>
        have opt : (Except.ok (ε := String) (some s)).toOption = some (some s) := rfl
        simp only [Option.bind_eq_bind, opt, Option.bind_some, electedIdentity seen]
        cases eqn : checkElected src s s text force src with
        | ok _ => rfl
        | error _ =>
          simp only [← Option.bind_eq_bind]
          rw [checked_exit plain]
          rfl

end StoredCompact
