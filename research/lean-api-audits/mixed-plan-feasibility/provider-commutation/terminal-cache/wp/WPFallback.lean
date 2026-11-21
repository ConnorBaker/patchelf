import Patchelf.Elf.MixedPathSpelling
import Std.Tactic.Do
open Patchelf.Elf ClassView StoredNeeded MappedRequirements NeededReplacement Std.Do
namespace ProviderWP
set_option mvcgen.warning false
def Holds (m : Except String α) (P : α → Prop) :=
  Triple (ps := .except String .pure) m ⌜True⌝ (fun a => ⌜P a⌝,fun _ => ⌜True⌝,PUnit.unit)

private theorem witness (m : Except String α) : Holds m (fun x => m = .ok x) := by
  cases m with
  | error _ => exact fun _ => trivial
  | ok _ => exact fun _ => rfl

private theorem holds_iff (m : Except String α) (P : α → Prop) :
    Holds m P ↔ ∀ x, m = .ok x → P x := by
  cases m with
  | error e => exact ⟨fun _ _ h => by contradiction,fun _ _ => trivial⟩
  | ok a => exact ⟨fun h x e => by cases e; exact h trivial,fun h _ => h a rfl⟩

attribute [local irreducible] interpret checkObservation retainForeignOperands roleNotes need elect providerPathPlan rolesMeaning
theorem fallback (src : ByteArray) (ps : List Names) (check : ByteArray → Except String Unit) :
    Holds (providerPathSpelling src none ps check) (fun x => check x = .ok ()) := by
  have e := fun b => witness (elect b)
  have p := fun s => witness (providerPathPlan src none ps s true true)
  have i := witness (interpret src)
  have o := fun wanted b => witness (checkObservation true wanted b)
  have c := fun b => witness (check b)
  have f := fun b => witness (retainForeignOperands src b)
  have n := witness (roleNotes src)
  have k := fun v m => witness (need v m)
  unfold Holds at *
  unfold providerPathSpelling
  simp only [Option.isSome_none,Option.isNone_none,Bool.false_and,Bool.false_eq_true,if_false]
  mvcgen [e,p,i,o,c,f,n,k]
  all_goals first | exact Except String | exact PostShape.except String .pure | infer_instance | skip
  all_goals grind

theorem fallback_ok (h : providerPathSpelling src none ps check = .ok out) : check out = .ok () :=
  (holds_iff _ _).mp (fallback src ps check) out h

theorem acceptedFirst (work : Except String ByteArray) (check : ByteArray → Except String Unit)
    (h : (do let x ← work; check x; pure x) = .ok out) : check out = .ok () := by
  apply (holds_iff _ _).mp _ out h
  have s := witness work
  have c := fun b => witness (check b)
  unfold Holds at *
  mvcgen [s,c]
  all_goals grind

#print axioms fallback_ok
#print axioms acceptedFirst
end ProviderWP
