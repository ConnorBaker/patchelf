import TraceAcquire
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FixedOrigin.GrowingNames.SymbolTrace.CellOrigins

private def H (a : E α) (P : α → Prop) := ∀ x, a = .ok x → P x
private theorem anyB (a : E α) (b : α → E β) (h : ∀ x, a = .ok x → H (b x) P) :
    H (a >>= b) P := by
  cases e : a with
  | error => intro x h; contradiction
  | ok x => exact h x e
private theorem invB (a : E α) (b : α → E β) (inv : α → Prop) (pre : H a inv)
    (next : ∀ x, inv x → H (b x) P) : H (a >>= b) P :=
  anyB a b fun x eq => next x (pre x eq)
private theorem retH {x : α} (h : P x) : H (pure x) P := by
  intro y e; cases e; exact h
private theorem ifH (b : Prop) [Decidable b] (x y : E α) (hx : H x P) (hy : H y P) :
    H (if b then x else y) P := by split <;> assumption
private def stepProp (p : β → Prop) : ForInStep β → Prop
  | .yield b | .done b => p b
private theorem listH (xs : List α) (init : β) (body : α → β → E (ForInStep β)) (inv : β → Prop)
    (start : inv init) (item : ∀ x a, inv a → H (body x a) (stepProp inv)) :
    H (forIn xs init body) inv := by
  induction xs generalizing init with
  | nil => exact retH start
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply anyB
    intro step success
    have st := item x init start step success
    cases step with
    | yield s => exact ih s st
    | done s => exact retH st
private theorem listMemH (xs : List α) (init : β) (body : α → β → E (ForInStep β)) (inv : β → Prop)
    (start : inv init) (item : ∀ x ∈ xs, ∀ a, inv a → H (body x a) (stepProp inv)) :
    H (forIn xs init body) inv := by
  induction xs generalizing init with
  | nil => exact retH start
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply anyB
    intro step ok
    have st := item x List.mem_cons_self init start step ok
    cases step with
    | done s => exact retH st
    | yield s => exact ih s st (fun y hy => item y (List.mem_cons_of_mem _ hy))

private theorem arrayH (xs : Array α) (init : β) (body : α → β → E (ForInStep β)) (inv : β → Prop)
    (start : inv init) (item : ∀ x ∈ xs, ∀ a, inv a → H (body x a) (stepProp inv)) :
    H (forIn xs init body) inv := by
  rw [← Array.forIn_toList]; exact listMemH _ _ _ _ start (fun x h => item x (by simpa using h))

def Linked (v : View) (rd : Reads) (c : Cell f) := ∃ sec ∈ v.sections, sec.kind = 11 ∧
  ∃ pool, v.sections[sec.link]? = some pool ∧ rd.slice pool.file = .ok c.pool
def sharing (r : Role f rd) := ∀ c ∈ r.symbols, c.pool = r.pool
def Evidence (v : View) (s : Source f rd) := (∀ c ∈ s.symbols, Linked v rd c) ∧
  (∀ r ∈ s.linked, sharing r) ∧ ∀ w ∈ s.worlds, ∀ r ∈ w.2, sharing r

private theorem cellPool {r : Cell f} (h : cell f b p = .ok r) : r.pool = p := by
  unfold cell at h; split at h <;> cases h; rfl

private def links (v : View) (rd : Reads) (state : MProd (Array (Role f rd)) (Array (Cell f))) :=
  (∀ c ∈ state.2, Linked v rd c) ∧ ∀ r ∈ state.1, sharing r
private def roles (xs : List (Role f rd)) := ∀ r ∈ xs, sharing r
private def worlds (xs : List (Nat × List (Role f rd))) := ∀ w ∈ xs, roles w.2
private def cells (p : ByteArray) (xs : Array (Cell f)) := ∀ c ∈ xs, c.pool = p
private theorem extend {xs : Array (Cell f)} (h : cells p xs) (ok : cell f b p = .ok c) : cells p (xs.push c) := by
  intro z hz; exact (Array.mem_push.mp hz).elim (h z) (fun e => e ▸ cellPool ok)

attribute [local irreducible] H in
set_option maxHeartbeats 900000 in
theorem evidence (v : View) (f : Format) (n : Nat) (rd : Reads) :
    H (trace v f n rd) (fun opt => ∀ s, opt = some s → Evidence v s) := by
  unfold trace
  apply invB _ _ (links v rd)
  · apply arrayH
    · simp [links]
    · intro sec mem acc prev
      split
      · cases h : v.sections[sec.link]? with
        | none => unfold H; intro _ h; contradiction
        | some p =>
          apply anyB _ _ (fun _ _ => ?_)
          apply anyB _ _ (fun pool seen => ?_)
          split
          · rename_i kind
            apply anyB _ _ (fun table _ => ?_)
            apply anyB _ _ (fun c got => ?_)
            apply retH
            refine ⟨?_,prev.2⟩
            intro z hz
            rcases Array.mem_push.mp hz with pre | eq
            · exact prev.1 _ pre
            · subst z; exact ⟨sec,mem,by simpa using kind,p,h,(cellPool got).symm ▸ seen⟩
          · apply anyB _ _ (fun _ _ => ?_)
            apply anyB _ _ (fun _ _ => ?_)
            apply retH; refine ⟨prev.1,?_⟩
            intro r hr
            rcases Array.mem_push.mp hr with pre | hp
            · exact prev.2 _ pre
            · subst r; simp [sharing]
      · exact retH prev
  · rintro ⟨linked,syms⟩ good
    dsimp only
    split
    · apply anyB _ _ (fun ws _ => ?_)
      apply invB _ _ worlds
      · apply listH
        · simp [worlds]
        · rintro ⟨page,ls,os⟩ acc prev
          apply invB _ _ roles
          · apply listH
            · simp [roles]
            · intro origin rs old
              apply anyB; rintro ⟨addr,rows⟩ _
              apply anyB; intro ext _
              cases ext with
              | none => unfold H; intro _ h; contradiction
              | some ext =>
                apply anyB; rintro ⟨va,pool⟩ _
                have finish (decl : Array (Cell f)) (selected : Option {c // rd.counts ls rows = .ok c})
                    (all : cells pool decl) :
                    H (do let strings ← pathRoleStrings pool rows
                          pure PUnit.unit
                          pure (.yield (rs ++ [⟨⟨addr,ext.len⟩,origin,ls,rows,pool,decl,strings,selected⟩])))
                       (stepProp roles) := by
                  apply anyB; intro strs _
                  apply retH; intro r hr
                  simp only [List.mem_append,List.mem_singleton] at hr
                  exact hr.elim (old r) (fun eq => eq ▸ all)
                dsimp only
                split
                · apply anyB _ _ (fun sym _ => ?_)
                  apply anyB _ _ (fun c _ => ?_)
                  split
                  · apply anyB _ _ (fun _ _ => ?_)
                    apply anyB _ _ (fun _ _ => ?_)
                    apply invB _ _ (cells pool)
                    · apply arrayH
                      · simp [cells]
                      · intro _ _ _ pre
                        apply anyB _ _ (fun _ _ => ?_)
                        apply anyB; intro z got; apply retH; exact extend pre got
                    · intro decl left
                      apply invB _ _ (cells pool)
                      · apply listH
                        · exact left
                        · intro count acc pre
                          cases count with
                          | none => exact retH pre
                          | some k =>
                            apply anyB _ _ (fun _ _ => ?_)
                            apply anyB; intro z got; apply retH; exact extend pre got
                      · intro final all; exact finish final _ all
                  · apply invB _ _ (cells pool)
                    · apply arrayH
                      · simp [cells]
                      · intro _ _ _ pre
                        apply anyB _ _ (fun _ _ => ?_)
                        apply anyB; intro z got; apply retH; exact extend pre got
                    · intro decl left
                      apply invB _ _ (cells pool)
                      · apply listH
                        · exact left
                        · intro count acc pre
                          cases count with
                          | none => exact retH pre
                          | some k =>
                            apply anyB _ _ (fun _ _ => ?_)
                            apply anyB; intro z got; apply retH; exact extend pre got
                      · intro final all; exact finish final _ all
                · exact finish #[] none (by simp [cells])
          · intro rs ok
            apply retH
            intro w hw
            simp only [List.mem_append,List.mem_singleton] at hw
            exact hw.elim (prev w) (fun eq => eq ▸ ok)
      · intro ws ok; apply retH; rintro s ⟨⟩; exact ⟨good.1,good.2,ok⟩
    · apply retH; rintro s ⟨⟩; exact ⟨good.1,good.2,by simp⟩

end FixedOrigin.GrowingNames.SymbolTrace.CellOrigins
