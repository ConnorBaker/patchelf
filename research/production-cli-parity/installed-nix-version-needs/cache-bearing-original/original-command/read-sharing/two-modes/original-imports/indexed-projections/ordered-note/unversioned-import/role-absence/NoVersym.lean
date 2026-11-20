import Patchelf.Elf.MappedPathSet
open Patchelf.Elf ClassView
namespace AbsentVersym
abbrev Holds (x : Except String α) (P : α → Prop) := ∀ y, x = .ok y → P y
theorem bindRight (x : Except String α) (k : α → Except String β)
    (h : ∀ a, Holds (k a) P) : Holds (x >>= k) P := by
  cases x with | error e => intro y eq; contradiction | ok a => exact h a
theorem bindGot (x : Except String α) (k : α → Except String β)
    (h : ∀ a, x = .ok a → Holds (k a) P) : Holds (x >>= k) P := by
  cases x with | error e => intro y eq; contradiction | ok a => exact h a rfl
theorem ifH (c : Prop) [Decidable c] (x y : Except String α) (P : α → Prop)
    (hx : Holds x P) (hy : Holds y P) : Holds (if c then x else y) P := by split <;> assumption
theorem pureH (h : P a) : Holds (pure a) P := by intro _ eq; cases eq; exact h
theorem invLoop (xs : List α) (f : α → β → Except String (ForInStep β))
    (P : β → Prop) (step : ∀ x s, P s → Holds (f x s) (fun y => P (match y with | .done r | .yield r => r)))
    (start : P init) : Holds (forIn xs init f) P := by
  induction xs generalizing init with
  | nil => exact pureH start
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bindGot; intro y eq
    have kept := step x init start _ eq
    cases y with | done r => exact pureH kept | yield r => exact ih kept

theorem noCollect (f : Format) (b : ByteArray) (tag : Nat) :
    (relaNameUses64 f b tag false).2 = #[] := by
  unfold relaNameUses64
  simp only [Bool.false_eq_true,↓reduceIte,Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ = xs
  generalize hs : (⟨0,#[]⟩ : MProd Nat (Array (Nat × Nat × Nat))) = state
  obtain ⟨init,uses⟩ := state
  injection hs with _ vu
  subst uses
  clear ‹0 = init›
  induction xs generalizing init with
  | nil => rfl
  | cons i is ih =>
    simp only [List.forIn_cons]
    split <;> apply ih

theorem observeMembers (v : View) (bs : ByteArray) (layers : List LoadPages) (rows : Array (Nat × Nat))
    (obs : Format → Nat → RelocationTable → Array InitialWord → α)
    (P : α → Prop) (always : ∀ f a t sites, P (obs f a t sites)) :
    Holds (v.observeRelocationRows bs (some layers) rows obs false) (fun ts => ∀ t ∈ ts, P t) := by
  unfold View.observeRelocationRows
  simp (config := {iota := false}) only [bind_pure]
  apply invLoop
  · intro x s prior
    obtain ⟨tag,len⟩ := x
    apply bindRight
    intro addr
    cases addr with
    | none => exact pureH prior
    | some addr =>
      apply bindRight; intro size
      apply ifH <;> (apply bindRight; intro kind)
      all_goals
        apply bindRight; intro permitted
        apply bindRight; intro entry
        apply ifH <;> (apply bindRight; intro count)
      all_goals
        apply bindRight; intro bounds
        apply ifH <;> (apply bindRight; intro records)
      all_goals
        apply ifH <;> (apply bindRight; intro checked)
      all_goals
        simp (config := {iota := false}) only [Bool.false_eq_true,↓reduceIte,Array.map_empty,pure_bind]
        apply pureH
        intro y hy
        rcases Array.mem_push.mp hy with old | rfl
        · exact prior _ old
        · exact always ..
  · simp

abbrev has (rows : Array (Nat × Nat)) := rows.any (·.1 == 0x6ffffff0)
theorem counts (v : View) (bs : ByteArray) (ls : List LoadPages) (rows : Array (Nat × Nat))
    (absent : has rows = false) : Holds (v.runtimeNameCounts64 bs ls rows) (fun c => c.uses = #[]) := by
  let obs := fun (fmt : Format) (_ : Nat) (t : RelocationTable) (_ : Array InitialWord) =>
    (t.role, if t.kind == 7 then relaNameUses64 fmt t.records t.role false else (0,#[]))
  have fold (ts : List (Nat × Nat × Array (Nat × Nat × Nat))) (h : ∀ x ∈ ts, x.2.2 = #[]) :
      ts.foldl (fun acc x => acc ++ x.2.2) #[] = #[] := by
    induction ts with
    | nil => rfl
    | cons x xs ih => simpa [h x (by simp)] using ih (fun y hy => h y (by simp [hy]))
  have good (ts) (h : v.observeRelocationRows bs (some ls) rows obs false = .ok ts) :
      ts.foldl (fun acc t => acc ++ t.2.2) #[] = #[] := by
    rw [← Array.foldl_toList]
    apply fold ts.toList
    simpa using observeMembers v bs ls rows obs (fun t => t.2.2 = #[])
      (fun f a t sites => by dsimp [obs]; split <;> simp [noCollect]) ts h
  intro c hc
  unfold View.runtimeNameCounts64 at hc
  unfold has at absent
  simp only [absent] at hc
  dsimp only [obs] at good
  cases recs : v.observeRelocationRows bs (some ls) rows obs false with
  | error msg =>
    dsimp only [obs] at recs
    rw [recs] at hc
    simp only [bind,Except.bind,pure,Except.pure] at hc
    repeat' (split at hc <;> try contradiction)
  | ok ts =>
    dsimp only [obs] at recs
    rw [recs] at hc
    have ok := good ts recs
    simp only [bind,Except.bind,pure,Except.pure] at hc
    repeat' (split at hc <;> try contradiction)
    all_goals cases hc; exact ok
