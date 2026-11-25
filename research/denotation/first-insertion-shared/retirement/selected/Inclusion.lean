import Snapshot
open Editor Dynamic
namespace PrefixComparison

/-- Every previous success has identical bytes. Every remaining refusal retains its error. -/
def Refines (old new : Except String α) : Prop :=
  match old, new with
  | .ok x, .ok y => x = y
  | .error x, .error y => x = y
  | .error _, .ok _ => True
  | .ok _, .error _ => False

private theorem project (f : α → β) {a b : Except String α} (h : Refines a b) :
    Refines (f <$> a) (f <$> b) := by
  cases a <;> cases b <;> simp_all [Refines, Functor.map, Except.map]

/-- The default construction is definitionally the preceding reader and writer. -/
theorem priorRows (src : ByteArray) (tag : Nat) (names : List ByteArray) page terminal keep :
    prependChecked src tag names page terminal keep false = Previous.prependChecked src tag names page terminal keep := rfl

private def choose (src : ByteArray) (tag : Nat) (name : ByteArray) (page : Option Nat)
    (terminal anchored : Bool) : Except String {b // ∃ t, Prepended src b tag [name] t} :=
  (prependChecked src tag [name] page terminal false anchored).map fun out =>
    ⟨out.val,terminal,out.property⟩

theorem name (src : ByteArray) (tag : Nat) (name : ByteArray) (page : Option Nat) :
    Refines (Previous.insertName src tag name page) (insertName src tag name page) := by
  apply project
  let pick := choose src tag name page
  change Refines
    (match pick false false with | .ok out => .ok out | .error err => pick true false <|> .error err)
    (match pick false false with | .ok out => .ok out | .error err => pick true false <|> pick false true <|> .error err)
  cases pick false false <;> cases pick true false <;> cases pick false true <;> first | rfl | trivial

private theorem onError (e : String) (b : Except String α) : Refines (.error e) (b <|> .error e) := by
  cases b <;> first | rfl | trivial

theorem flag (src : ByteArray) (keep : Bool) (page : Option Nat) :
    Refines (Previous.noDefaultLib src keep page) (noDefaultLib src keep page) := by
  apply project
  unfold checkedFlag
  cases checkedWords src flagWords (updateFlags keep page) with
  | ok out => rfl
  | error err => exact onError err _

end PrefixComparison
