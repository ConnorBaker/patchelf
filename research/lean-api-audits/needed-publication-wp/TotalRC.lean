import Std.WP
namespace Std.WP.Triple
theorem success_of_excluded_error {x : Except ε α} {Q : α → Prop}
    (law : Triple x True Q (fun _ => False)) : ∃ a, x = .ok a ∧ Q a := by
  cases x with
  | ok a => exact ⟨a,rfl,law.le_wp trivial⟩
  | error e => exact False.elim (law.le_wp trivial)
end Std.WP.Triple
#print axioms Std.WP.Triple.success_of_excluded_error
