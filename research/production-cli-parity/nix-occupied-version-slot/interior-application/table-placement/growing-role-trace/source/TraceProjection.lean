import TraceKernel
open Patchelf.Elf Patchelf.Elf.ClassView
namespace FixedOrigin.GrowingNames.SymbolTrace

def Projects (fn : α → β) (x : E α) (y : E β) := ∀ a, x = .ok a → y = .ok (fn a)
private theorem pureP (fn : α → β) (x : α) : Projects fn (pure x) (pure (fn x)) := by
  intro _ e; cases e; rfl
private theorem failP (a : String) (x : E β) : Projects (fn : α → β) (.error a) x := by
  intro _ e; contradiction
private theorem bindP (map : α → β) {a : E α} {b : E β} {k : α → E γ} {l : β → E δ}
    (ha : Projects map a b) (hl : ∀ x, Projects out (k x) (l (map x))) :
    Projects out (a >>= k) (b >>= l) := by
  intro z success
  cases h : a with
  | error e => simp [h,Bind.bind,Except.bind] at success
  | ok x => simpa only [ha x h,Bind.bind,Except.bind] using hl x z (by simpa only [h,Bind.bind,Except.bind] using success)
private theorem sameP {a : E α} {k : α → E γ} {l : α → E δ}
    (hl : ∀ x, Projects out (k x) (l x)) : Projects out (a >>= k) (a >>= l) :=
  bindP id (fun _ => id) hl
private def step (f : α → β) : ForInStep α → ForInStep β
  | .done x => .done (f x)
  | .yield x => .yield (f x)
private theorem listP (map : α → β) (xs : List ι) (init : α)
    (a : ι → α → E (ForInStep α)) (b : ι → β → E (ForInStep β))
    (one : ∀ i s, Projects (step map) (a i s) (b i (map s))) :
    Projects map (forIn xs init a) (forIn xs (map init) b) := by
  induction xs generalizing init with
  | nil => exact pureP _ _
  | cons i xs ih =>
    simp only [List.forIn_cons]
    apply bindP _ (one i init)
    intro s; cases s with
    | done x => exact pureP _ _
    | yield x => exact ih x
private theorem arrP (map : α → β) (xs : Array ι) (init : α)
    (a : ι → α → E (ForInStep α)) (b : ι → β → E (ForInStep β))
    (one : ∀ i s, Projects (step map) (a i s) (b i (map s))) :
    Projects map (forIn xs init a) (forIn xs (map init) b) := by
  rw [←Array.forIn_toList,←Array.forIn_toList]; exact listP _ _ _ _ _ one
private theorem arrP' (map : α → β) (xs : Array ι) (init : α) (dest : β)
    (a : ι → α → E (ForInStep α)) (b : ι → β → E (ForInStep β))
    (eq : map init = dest) (one : ∀ i s, Projects (step map) (a i s) (b i (map s))) :
    Projects map (forIn xs init a) (forIn xs dest b) := by subst dest; exact arrP _ _ _ _ _ one
private theorem cellP : Projects Cell.value (cell f tab pool) (StoredRunpath.names f tab pool) :=
  by
    intro c h
    unfold cell at h
    split at h <;> cases h
    assumption
private theorem markedP (x : E α) : Projects Subtype.val (StoredNeeded.marked x) x :=
  fun a _ => a.property
private theorem pureEq {f : α → β} (x : α) (y : β) (eq : f x = y) : Projects f (pure x) (pure y) :=
  eq ▸ pureP _ _
private def links (s : MProd (Array (Role f rd)) (Array (Cell f))) :=
  MProd.mk (s.1.map Role.value) (s.2.map Cell.value)
private def pages (xs : List (Nat × List (Role f rd))) := xs.map fun w => (w.1,w.2.map Role.value)
private def names (xs : Array (Cell f)) := xs.map Cell.value
private def roles (xs : List (Role f rd)) := xs.map Role.value

macro "finishP" : tactic => `(tactic|
  repeat' first
    | (apply pureEq; solve | rfl | simp [links,roles,names,pages,step,Role.value,Source.value])
    | with_reducible apply sameP (fun _ => ?_))

set_option linter.unusedSimpArgs false
attribute [local irreducible] Projects in
set_option maxHeartbeats 1600000 in
theorem projected (v : View) (f : Format) (n : Nat) (rd : Reads) :
    Projects (Option.map (Source.value v)) (trace v f n rd) (core v f n rd) := by
  unfold trace core
  apply bindP links
  · apply arrP' _ _ _ _ _ _ (by simp [links])
    intro sec acc
    split
    · cases h : v.sections[sec.link]? with
      | none => exact failP _ _
      | some pool =>
        apply sameP; intro _
        apply sameP; intro bytes
        split
        · apply sameP; intro tab
          apply bindP _ cellP; intro c
          finishP
        · apply sameP; intro rows
          apply sameP; intro strings
          finishP
    · exact pureP _ _
  · rintro ⟨linked,symbols⟩
    dsimp only
    split
    · apply sameP; intro ws
      apply bindP pages
      · apply listP
        rintro ⟨page,ls,os⟩ acc
        apply bindP roles
        · apply listP
          intro origin rs
          apply sameP; rintro ⟨addr,rows⟩
          apply sameP; intro ext
          cases ext with
          | none => exact failP _ _
          | some e =>
            apply sameP; rintro ⟨_,pool⟩
            dsimp only
            split
            · apply sameP; intro sym
              apply bindP _ (markedP _); rintro ⟨counts,seen⟩
              split
              · apply sameP; intro _
                apply sameP; intro _
                apply bindP names
                · apply arrP' _ _ _ _ _ _ (by simp [names]); intro _ _
                  apply sameP; intro _
                  apply bindP _ cellP; intro _
                  finishP
                · intro decl
                  apply bindP names
                  · apply listP; intro opt acc
                    cases opt with
                    | none => exact pureP _ _
                    | some bound =>
                      apply sameP; intro _
                      apply bindP _ cellP; intro _
                      finishP
                  · intro final
                    apply sameP; intro strings
                    finishP
              · apply bindP names
                · apply arrP' _ _ _ _ _ _ (by simp [names]); intro _ _
                  apply sameP; intro _
                  apply bindP _ cellP; intro _
                  finishP
                · intro decl
                  apply bindP names
                  · apply listP; intro opt acc
                    cases opt with
                    | none => exact pureP _ _
                    | some bound =>
                      apply sameP; intro _
                      apply bindP _ cellP; intro _
                      finishP
                  · intro final
                    apply sameP; intro strings
                    finishP
            · apply sameP; intro strings
              finishP
        · intro rs
          finishP
      · intro ws
        exact pureP _ _
    · exact pureP _ _
end FixedOrigin.GrowingNames.SymbolTrace
