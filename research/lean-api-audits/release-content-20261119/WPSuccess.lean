import Std.WP
namespace Std.WP.Triple
/-- Extract the postcondition from the SAME actual successful Except computation. -/
theorem post_of_ok {x : Except ε α} {P : Prop} {Q : α → Prop} {E : ε → Prop}
    (spec : Triple x P Q E) (pre : P) (observed : x = .ok value) : Q value := by
  subst x
  exact spec.le_wp pre
end Std.WP.Triple
