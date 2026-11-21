import Fitting
import Std.Tactic.Do
open Std.Do
set_option autoImplicit false
abbrev Exact {α : Type} (x : Except String α) (P : α → Prop) (E : String → Prop) :=
  Triple (ps := .except String .pure) x ⌜True⌝ (fun a => ⌜P a⌝,fun e => ⌜E e⌝,PUnit.unit)

theorem retained (src : ByteArray) (pairs : List StoredNeeded.Names) (page : Nat)
    (role : MappedRequirements.Source) (source : Option MappedRequirements.Source)
    (reason : String) (wanted : StoredNeeded.Observation)
    (P Q : ByteArray → Prop) (result : ∀ v, P v → Q v) (E : String → Prop) (early : E reason)
    (hs : ∀ old name, Exact (ClassView.replaceSlot src name false page (some old)) (fun _ => True) E)
    (hc : ∀ b, Exact (checkObservation true wanted b) (fun _ => True) E)
    (hf : ∀ b, Exact (finishWith src b source pairs) (P) E)
    (hr : ∀ b, Exact (retainForeignOperands src b) (fun _ => True) E) :
    Exact (fitting src pairs page role source reason wanted) (Q) E := by
  unfold Exact at *
  unfold fitting
  mvcgen -elimLets +jp [hs,hc,hf,hr]
  trace_state
  all_goals grind
#print axioms retained
