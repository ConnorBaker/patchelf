import Fitting
import Std.WP
open Std.WP Lean.Order
set_option experimental.vcgen true
set_option autoImplicit false

theorem retained (src : ByteArray) (pairs : List StoredNeeded.Names) (page : Nat)
    (role : MappedRequirements.Source) (source : Option MappedRequirements.Source)
    (reason : String) (wanted : StoredNeeded.Observation)
    (P Q : ByteArray → Prop) (result : ∀ v, P v → Q v) (E : String → Prop) (early : E reason)
    (hs : ∀ old name, ⦃True⦄ ClassView.replaceSlot src name false page (some old) ⦃fun _ => True; E⦄)
    (hc : ∀ b, ⦃True⦄ checkObservation true wanted b ⦃fun _ => True; E⦄)
    (hf : ∀ b, ⦃True⦄ finishWith src b source pairs ⦃P; E⦄)
    (hr : ∀ b, ⦃True⦄ retainForeignOperands src b ⦃fun _ => True; E⦄) :
    ⦃True⦄ fitting src pairs page role source reason wanted ⦃Q; E⦄ := by
  vcgen +jp [fitting,hs,hc,hf,hr]
  trace_state
  all_goals grind
#print axioms retained
