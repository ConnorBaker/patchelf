import RowTransport
import NameCore
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FixedOrigin.GrowingNames.RowTrace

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
private theorem arrayH (xs : Array α) (init : β) (body : α → β → E (ForInStep β)) (inv : β → Prop)
    (start : inv init) (item : ∀ x a, inv a → H (body x a) (stepProp inv)) :
    H (forIn xs init body) inv := by
  rw [← Array.forIn_toList]; exact listH _ _ _ _ start item

def SectionRead (f : Format) (rd : Reads) (r : PathNameRole) :=
  rd.rows ⟨r.extent.pos,r.extent.len/f.dynamic.size*f.dynamic.size⟩ = .ok r.rows ∧
    ∃ s, rd.slice s = .ok r.pool
def RuntimeRead (rd : Reads) (r : PathNameRole) :=
  rd.dynamic r.layers r.phtOrigin = .ok (r.extent.pos,r.rows) ∧
    ∃ addr, rd.pool r.layers r.rows = .ok (addr,r.pool)
private def linkedInv (f : Format) (rd : Reads) (p : MProd (Array PathNameRole) DeclaredSymbolNames) := ∀ r ∈ p.1, SectionRead f rd r
private def rolesInv (rd : Reads) (xs : List PathNameRole) := ∀ r ∈ xs, RuntimeRead rd r
private def worldsInv (rd : Reads) (xs : List (Nat × List PathNameRole)) := ∀ w ∈ xs, rolesInv rd w.2

attribute [local irreducible] H in
set_option maxHeartbeats 600000 in
theorem evidence (v : View) (f : Format) (n : Nat) (read : Reads) :
    H (core v f n read) (fun result => ∀ s, result = some s → s.view = v ∧ ((∀ r ∈ s.linked, SectionRead f read r) ∧ ∀ w ∈ s.worlds, ∀ r ∈ w.2, RuntimeRead read r)) := by
  unfold core
  apply invB _ _ (linkedInv f read)
  · apply arrayH
    · simp [linkedInv]
    · intro sec acc previous
      split
      · cases h : v.sections[sec.link]? with
        | none => unfold H; intro _ h; contradiction
        | some pool =>
          apply anyB _ _ (fun _ _ => ?_)
          apply anyB _ _ (fun bytes poolSeen => ?_)
          split
          · apply anyB _ _ (fun _ _ => ?_)
            apply anyB _ _ (fun _ _ => ?_)
            exact retH previous
          · apply anyB _ _ (fun rows rowSeen => ?_)
            apply anyB _ _ (fun strings _ => ?_)
            apply retH
            intro r hr
            exact (Array.mem_push.mp hr).elim (previous r) (fun eq => eq ▸ ⟨rowSeen,_,poolSeen⟩)
      · exact retH previous
  · rintro ⟨linked,syms⟩ good
    dsimp only
    split
    · apply anyB _ _ (fun worlds _ => ?_)
      apply invB _ _ (worldsInv read)
      · apply listH
        · simp [worldsInv]
        · rintro ⟨page,ls,origins⟩ acc old
          apply invB _ _ (rolesInv read)
          · apply listH
            · simp [rolesInv]
            · intro origin rs prev
              apply anyB
              rintro ⟨addr,rows⟩ rowSeen
              apply anyB
              intro ex _
              cases ex with
              | none => unfold H; intro _ h; contradiction
              | some ext =>
                apply anyB
                rintro ⟨base,pool⟩ poolSeen
                have finish (decl : DeclaredSymbolNames) (uses : Array (Nat × Nat × Nat)) :
                    H (do let strings ← pathRoleStrings pool rows
                          pure PUnit.unit
                          pure (.yield (rs ++ [⟨⟨addr,ext.len⟩,origin,ls,rows,pool,decl,strings,uses⟩])))
                       (stepProp (rolesInv read)) := by
                  apply anyB
                  intro strings _
                  apply retH
                  intro r hr
                  simp only [List.mem_append,List.mem_singleton] at hr
                  exact hr.elim (prev r) (fun eq => eq ▸ ⟨rowSeen,_,poolSeen⟩)
                dsimp only
                split
                · apply anyB _ _ (fun _ _ => ?_)
                  apply anyB _ _ (fun c _ => ?_)
                  split
                  · apply anyB _ _ (fun _ _ => ?_)
                    apply anyB _ _ (fun _ _ => ?_)
                    apply anyB _ _ (fun _ _ => ?_)
                    apply anyB _ _ (fun decl _ => ?_)
                    exact finish decl c.uses
                  · apply anyB _ _ (fun _ _ => ?_)
                    apply anyB _ _ (fun decl _ => ?_)
                    apply anyB _ _ (fun final _ => ?_)
                    exact finish final c.uses
                · exact finish #[] #[]
          · intro rs verified
            apply retH
            intro w wh
            simp only [List.mem_append,List.mem_singleton] at wh
            exact wh.elim (old w) (fun eq => eq ▸ verified)
      · intro ws verified
        apply retH
        rintro s ⟨⟩; exact ⟨rfl,good,verified⟩
    · apply retH
      rintro s ⟨⟩; exact ⟨rfl,good,by simp⟩
end FixedOrigin.GrowingNames.RowTrace
#print axioms FixedOrigin.GrowingNames.RowTrace.evidence
