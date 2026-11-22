import Std.Do.Triple
open Std.Do
namespace PublicationCheck
abbrev Result := Option (Except String (IO Unit))
def specifies (p wanted : Result) :=
  Triple (m := ExceptT String Option) p ⌜True⌝
    post⟨fun w => ⌜some (.ok w) = wanted⌝, fun e => ⌜some (.error e) = wanted⌝, fun _ => ⌜none = wanted⌝⟩
theorem specifies_iff (p wanted : Result) : specifies p wanted ↔ p = wanted := by
  cases p with
  | none => change (True → none = wanted) ↔ _; simp
  | some x => cases x <;> change (True → _ = wanted) ↔ _ <;> simp
end PublicationCheck
