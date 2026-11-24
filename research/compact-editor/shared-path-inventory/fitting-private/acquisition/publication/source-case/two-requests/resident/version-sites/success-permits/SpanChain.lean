import PermitAlgebra
import Init.Data.Range.Lemmas
open Acquisition Editor Header Versions VersionOptic
namespace VersionPermission

set_option linter.unusedSimpArgs false

private theorem finish (b : ByteArray) (t : Area → Bool) (xs : List Nat) (F : α → β) (cost : α → Bool)
    (p : Nat → α → Reading (ForInStep α)) (q : Nat → β → Reading (ForInStep β))
    (h : ∀ i s, weight (cost s) (inspect b t (q i (F s))) =
      scored (stepMap F) (stepCost cost) (inspect b t (p i s))) (s : α) (empty : cost s = true)
    (a : α → γ) (g : β → δ) (f : γ → δ) (c : γ → Bool)
    (endMap : ∀ v, g (F v) = f (a v)) (endCost : ∀ v, c (a v) = cost v) :
    next (inspect b t (forIn xs (F s) q)) (fun v => some (true,g v)) =
      scored f c (next (inspect b t (forIn xs s p)) (fun v => some (true,a v))) := by
  have hf := weightedFor b t xs F cost p q h s
  simp only [empty,weight,Bool.true_and,Option.map_id_fun,id_eq,Prod.eta] at hf
  change Option.map id (inspect b t (forIn xs (F s) q)) = _ at hf
  rw [Option.map_id_fun,id_eq] at hf
  rw [hf]
  cases hist : inspect b t (forIn xs s p) with
  | none => rfl
  | some y => obtain ⟨v,x⟩ := y; simp [next,scored,weight,endMap,endCost]

theorem chain (b : ByteArray) (t : Area → Bool) (f : Format) (start stop n w : Nat)
    (F : α → β) (C : α → Bool) (p : Nat → Nat → Reading (List α)) (q : Nat → Nat → Reading (List β))
    (visit : ∀ pos lim, pos+w ≤ lim → lim ≤ stop →
      inspect b t (q pos lim) = scored (List.map F) (List.all · C) (inspect b t (p pos lim))) :
    inspect b t (Versions.chain f start stop n w q) =
      scored (List.map F) (List.all · C) (inspect b t (Versions.chain f start stop n w p)) := by
  let liftS : Nat × Array α → Nat × Array β := fun (x,s) => (x,s.map F)
  let costS : Nat × Array α → Bool := fun x => x.2.toList.all C
  unfold Versions.chain
  split
  · rfl
  · simp only [bindSeen,Std.Legacy.Range.forIn_eq_forIn_range',pureSeen]
    have empty : liftS (start,#[]) = (start,#[]) := by simp [liftS]
    rw [←empty]
    apply finish b t _ liftS costS (s := (start,#[]))
    · intro i s; rcases s with ⟨pos,rs⟩
      dsimp only [liftS,Prod.fst,Prod.snd]
      split
      · rfl
      · simp only [bindSeen]
        cases el : inspect b t (field f (pos+w-4) 4) with
        | none => rfl
        | some z =>
          obtain ⟨u,delta⟩ := z
          simp only [next,Option.bind_some]
          let lim := if delta == 0 then stop else pos+delta
          by_cases link : ((delta == 0) == (i+1 == n) && decide (pos+w ≤ lim) && decide (lim ≤ stop)) = true
          · obtain ⟨⟨_,fits⟩,bound⟩ := by simpa only [Bool.and_eq_true,decide_eq_true_eq] using link
            simp only [show (if delta == 0 then stop else pos+delta) = lim from rfl,link,ite_true,bindSeen,visit _ _ fits bound]
            cases got : inspect b t (p pos lim) with
            | none => rfl
            | some pair =>
              obtain ⟨v,xs⟩ := pair
              simp [next,weight,scored,stepMap,stepCost,costS,liftS,pureSeen,Array.map_append,
                Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
          · simp only [show (if delta == 0 then stop else pos+delta) = lim from rfl,link,ite_false,throwSeen,bindSeen]; rfl
    · rfl
    · intro s; cases s; simp [liftS]
    · intro s; rfl
end VersionPermission
