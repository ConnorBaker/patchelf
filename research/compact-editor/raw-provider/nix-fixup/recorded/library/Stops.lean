import Std.WP.Triple.SpecLemmas
open Std.WP Lean.Order
namespace RecordedLibrary
private def untilStop : List Bool → Nat
  | [] => 0
  | true :: _ => 1
  | false :: xs => 1 + untilStop xs
private def tick (stop : Bool) (_ : Unit) : StateM Nat (ForInStep Unit) := fun n =>
  (if stop then .done () else .yield (), n+1)
/-- A stock single-monad invariant counts the first successful probe, including repeated misses. -/
theorem firstStop (flags : List Bool) (start : Nat) :
    Triple (forIn flags () tick) (fun n => n + untilStop flags = start + untilStop flags)
      (fun _ n => n = start + untilStop flags) estack⟨⟩ := by
  let inv := fun (_ : List Bool) (suffix : List Bool) (_ : Unit) n => n + untilStop suffix = start + untilStop flags
  have law := Spec.forIn_list (m := StateM Nat) (xs := flags) (init := ()) (f := tick)
    (eposts := estack⟨⟩) inv (by
      intro _ a rest _ u
      constructor
      intro n was
      cases a
      · change n+1+untilStop rest = start+untilStop flags
        change n+(1+untilStop rest) = start+untilStop flags at was
        rwa [Nat.add_assoc]
      · exact was)
  simpa [inv,untilStop] using law
#print axioms firstStop
end RecordedLibrary
