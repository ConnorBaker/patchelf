import Evaluation
import Init.Data.Range.Lemmas
open Editor Header Versions Acquisition
namespace VersionOptic

private def stepMap (F : α → β) : ForInStep α → ForInStep β
  | .done s => .done (F s)
  | .yield s => .yield (F s)

private theorem forMap (b : ByteArray) (xs : List Nat) (F : α → β)
    (p₁ : Nat → α → Reading (ForInStep α)) (p₂ : Nat → β → Reading (ForInStep β))
    (step : ∀ i s, eval b (p₂ i (F s)) = (eval b (p₁ i s)).map (stepMap F)) (s : α) :
    eval b (forIn xs (F s) p₂) = (eval b (forIn xs s p₁)).map F := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons,evalBind,step]
    cases h : eval b (p₁ a s) with
    | error => rfl
    | ok st =>
      cases st with
      | done => rfl
      | yield s' => exact ih s'

private theorem finishFor (b : ByteArray) (xs : List Nat) (F : α → β) (G : ρ → σ)
    (p₁ : Nat → α → Reading (ForInStep α)) (p₂ : Nat → β → Reading (ForInStep β))
    (k₁ : α → Except String ρ) (k₂ : β → Except String σ) (s : α)
    (step : ∀ i v, eval b (p₂ i (F v)) = (eval b (p₁ i v)).map (stepMap F))
    (last : ∀ v, k₂ (F v) = (k₁ v).map G) :
    (eval b (forIn xs (F s) p₂) >>= k₂) = (eval b (forIn xs s p₁) >>= k₁).map G := by
  rw [forMap _ _ _ _ _ step]
  cases h : eval b (forIn xs s p₁) with
  | error => rfl
  | ok v => exact last v

theorem chainMap (b : ByteArray) (f : Format) (start stop n w : Nat) (F : α → β)
    (p₁ : Nat → Nat → Reading (List α)) (p₂ : Nat → Nat → Reading (List β))
    (visit : ∀ pos lim, pos+w ≤ lim → lim ≤ stop →
      eval b (p₂ pos lim) = (eval b (p₁ pos lim)).map (List.map F)) :
    eval b (chain f start stop n w p₂) = (eval b (chain f start stop n w p₁)).map (List.map F) := by
  let liftS : Nat × Array α → Nat × Array β := fun (p,rs) => (p,rs.map F)
  unfold chain
  split
  · simp only [evalBind,evalThrow]; rfl
  · simp only [evalBind,Std.Legacy.Range.forIn_eq_forIn_range']
    have empty : liftS (start,#[]) = (start,#[]) := by simp [liftS]
    rw [←empty]
    apply finishFor b _ liftS (List.map F) (s := (start,#[]))
    · intro i v
      rcases v with ⟨pos,rs⟩
      dsimp only [liftS,Prod.fst,Prod.snd]
      split
      · simp only [evalBind,evalThrow]; rfl
      · simp only [evalBind]
        cases hd : eval b (field f (pos + w - 4) 4) with
        | error => rfl
        | ok delta =>
          simp only [okBind]
          let lim := if delta == 0 then stop else pos+delta
          by_cases link : ((delta == 0) == (i+1 == n) && decide (pos+w ≤ lim) && decide (lim ≤ stop)) = true
          · obtain ⟨⟨_,fits⟩,endBound⟩ := by simpa only [Bool.and_eq_true,decide_eq_true_eq] using link
            simp only [show (if delta == 0 then stop else pos+delta) = lim from rfl,link,ite_true,evalBind,visit _ _ fits endBound]
            cases hv : eval b (p₁ pos lim) with
            | error => rfl
            | ok xs => simp [Except.map,stepMap]
          · simp only [show (if delta == 0 then stop else pos+delta) = lim from rfl,link]; rfl
    · intro v; cases v; simp [evalPure,liftS,Except.map]

def valueAt (value : Nat → α) (s : Named Unit) : Named α := (s.1,s.2.1,value s.2.1)

theorem layoutMap (b : ByteArray) (f : Format) (length pos size count : Nat) (definition : Bool)
    (get : Nat → Reading α) (value : Nat → α)
    (readable : ∀ off, off+4 ≤ pos+size → eval b (get off) = .ok (value off)) :
    eval b (layout get f length pos size count definition) =
      (eval b (sites f length pos size count definition)).map (List.map (valueAt value)) := by
  unfold sites layout
  by_cases bad : pos+size > length
  · simp only [bad,ite_true,evalBind,evalThrow]; rfl
  · simp only [bad,ite_false]
    apply chainMap
    intro base limit headBound limitBound
    simp only [evalBind]
    cases rev : eval b (field f base 2) with
    | error => rfl
    | ok rev =>
      simp only [okBind]
      split
      · simp only [evalBind]
        cases cnt : eval b (field f (base + if definition then 6 else 2) 2) with
        | error => rfl
        | ok n =>
          simp only [okBind]
          let head := if definition then 20 else 16
          cases hd : eval b (field f (base+head-8) 4) with
          | error => rfl
          | ok aux =>
            simp only [okBind]
            by_cases overlaps : aux < head
            · simp only [show (if definition then 20 else 16) = head from rfl,overlaps,ite_true,evalBind,evalThrow]; rfl
            · simp only [show (if definition then 20 else 16) = head from rfl,overlaps,ite_false]
              let auxGet {β : Type} (g : Nat → Reading β) (a _ : Nat) : Reading (List (Named β)) := do
                let off := if definition then a else a+8
                return [(false,off,←g off)]
              let auxWidth := if definition then 8 else 16
              have auxMap := chainMap b f (base+aux) limit n auxWidth (valueAt value)
                (auxGet (fun _ => pure ())) (auxGet get) (by
                  intro a l body last
                  have inside : (if definition then a else a+8)+4 ≤ pos+size := by
                    dsimp [auxWidth] at body; cases definition <;> simp_all <;> omega
                  simp only [auxGet,evalBind,readable _ inside,evalPure,okBind]
                  rfl)
              simp only [evalBind]
              rw [auxMap]
              cases h : eval b (chain f (base+aux) limit n auxWidth (auxGet (fun _ => pure ()))) with
              | error => rfl
              | ok names =>
                cases definition with
                | true => rfl
                | false =>
                  have bound : base+4+4 ≤ pos+size := by simp at headBound; omega
                  change eval b (get (base+4) >>= fun v => pure ((true,base+4,v) :: names.map (valueAt value))) = _
                  rw [evalBind,readable _ bound,okBind]; rfl
      · rfl

end VersionOptic
