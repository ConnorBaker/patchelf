import Compat
import Local
open Acquisition Editor Header
set_option linter.unusedSimpArgs false
namespace VersionPermission

private theorem spansBind (q : Query α) (k : α → Query β) (src : ByteArray) :
    (q >>= k).spans src = q.spans src ++ (k (q.run src)).spans src := by
  induction q with
  | done => rfl
  | bytes a rest ih => exact congrArg (a :: ·) (ih _)

abbrev Seen (α : Type) := Option (Bool × α)
def inspect (src : ByteArray) (test : Area → Bool) (q : Reading α) : Seen α :=
  (VersionOptic.eval src q).toOption.map fun v => ((q.run.spans src).all test,v)
def weight (c : Bool) (x : Seen α) : Seen α := x.map (fun (b,v) => (c && b,v))
def next (x : Seen α) (k : α → Seen β) : Seen β := Option.bind x fun (c,v) => weight c (k v)
@[simp] theorem pureSeen (src : ByteArray) (t : Area → Bool) (v : α) : inspect src t (pure v) = some (true,v) := rfl
@[simp] theorem throwSeen (src : ByteArray) (t : Area → Bool) (e : String) : inspect src t (throw e : Reading α) = none := rfl
@[simp] theorem bindSeen (src : ByteArray) (t : Area → Bool) (q : Reading α) (k : α → Reading β) :
    inspect src t (q >>= k) = next (inspect src t q) (fun v => inspect src t (k v)) := by
  simp only [inspect,VersionOptic.evalBind,ExceptT.run_bind,spansBind,List.all_append]
  cases h : q.run.run src with
  | error e => simp [VersionOptic.eval,h,next,Except.toOption,Bind.bind,Except.bind]
  | ok a =>
    simp only [VersionOptic.eval,h,VersionOptic.okBind,Except.toOption,Option.map_some]
    simp only [next,Option.bind_some]; cases (k a).run.run src <;> rfl

def scored (F : α → β) (cost : α → Bool) (x : Seen α) : Seen β :=
  x.map fun (b,a) => (b && cost a,F a)

def stepMap (F : α → β) : ForInStep α → ForInStep β
  | .done a => .done (F a)
  | .yield a => .yield (F a)

def stepCost (cost : α → Bool) : ForInStep α → Bool
  | .done a | .yield a => cost a

theorem weightedFor (b : ByteArray) (t : Area → Bool) (xs : List Nat) (F : α → β) (cost : α → Bool)
    (p : Nat → α → Reading (ForInStep α)) (q : Nat → β → Reading (ForInStep β))
    (h : ∀ i s, weight (cost s) (inspect b t (q i (F s))) =
      scored (stepMap F) (stepCost cost) (inspect b t (p i s))) (s : α) :
    weight (cost s) (inspect b t (forIn xs (F s) q)) = scored F cost (inspect b t (forIn xs s p)) := by
  induction xs generalizing s with
  | nil => simp [weight,scored,Bool.and_comm,List.forIn_nil]
  | cons i rest ih =>
    simp only [List.forIn_cons,bindSeen]
    have one := h i s
    cases hp : inspect b t (p i s) with
    | none =>
      cases hq : inspect b t (q i (F s)) <;> simp_all [weight,scored,next]
    | some entry =>
      obtain ⟨u,st⟩ := entry
      cases hq : inspect b t (q i (F s)) with
      | none => simp [hq,hp,weight,scored] at one
      | some e =>
        obtain ⟨v,z⟩ := e
        obtain ⟨hc,rfl⟩ : (cost s && v) = (u && stepCost cost st) ∧ z = stepMap F st := by
          simpa [hp,hq,weight,scored] using one
        cases st with
        | done x =>
          simp [next,weight,scored,stepMap,stepCost] at hc ⊢
          exact hc
        | yield x =>
          simp only [stepCost] at hc
          have tail := ih x
          cases ho : inspect b t (forIn rest x p) with
          | none =>
            cases hn : inspect b t (forIn rest (F x) q) <;>
              simp_all [next,weight,scored,stepMap]
          | some en =>
            obtain ⟨a,y⟩ := en
            cases hn : inspect b t (forIn rest (F x) q) with
            | none => simp [ho,hn,weight,scored] at tail
            | some gn =>
              obtain ⟨c,w⟩ := gn
              obtain ⟨ht,rfl⟩ : (cost x && c) = (a && cost y) ∧ w = F y := by
                simpa [ho,hn,weight,scored] using tail
              simp [ho,hn,next,weight,scored,stepMap,Bool.and_assoc] at *
              grind
end VersionPermission
