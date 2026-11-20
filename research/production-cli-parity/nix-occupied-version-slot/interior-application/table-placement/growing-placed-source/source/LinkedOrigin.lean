import PathRoleOrigins
open Patchelf.Elf Patchelf.Elf.ClassView FixedOrigin.GrowingNames
namespace FixedOrigin.Normal
private def Result (x : E α) (P : α → Prop) := ∀ a, x = .ok a → P a
private theorem extract {a : E α} (x : α) (got : a=.ok x) (r : Result a P) : P x := r x got
private theorem use (x : E α) (k : α → E β) (h : ∀ a, x=.ok a → Result (k a) P) :
    Result (x >>= k) P := by
  cases hx : x with
  | error e => intro _ s; contradiction
  | ok a => exact h a hx
private theorem done {x : α} (h : P x) : Result (pure x) P := by intro _ s; cases s; exact h
private def Stepped (P : α → Prop) : ForInStep α → Prop
  | .done x | .yield x => P x
private theorem each (xs : List α) (k : α → β → E (ForInStep β)) (z : β) (P : β → Prop)
    (start : P z) (next : ∀ x ∈ xs, ∀ b, P b → Result (k x b) (Stepped P)) :
    Result (forIn xs z k) P := by
  induction xs generalizing z with
  | nil => exact done start
  | cons a as ih =>
    rw [List.forIn_cons]; apply use; intro step yes
    have st := next a (by simp) z start step yes
    cases step with
    | done x => exact done st
    | yield x => exact ih x st (fun y hy => next y (by simp [hy]))

def LinkedAt (v : View) (rd : Reads) (r : PathNameRole) := ∃ sec ∈ v.sections,
  sec.kind = 6 ∧ sec.file = r.extent ∧ ∃ tab, v.sections[sec.link]? = some tab ∧ rd.slice tab.file = .ok r.pool

attribute [local irreducible] Result in
private theorem fromCore (v : View) (f : Format) (n : Nat) (rd : Reads) :
    Result (core v f n rd) (fun o => ∀ s, o=some s → ∀ r∈s.linked, LinkedAt v rd r) := by
  let P := fun (acc : MProd (Array PathNameRole) DeclaredSymbolNames) => ∀ r ∈ acc.1, LinkedAt v rd r
  unfold core
  apply use
  intro acc ok
  have step : P acc := by
    apply extract acc ok
    rw [←Array.forIn_toList]
    apply each
    · simp [P]
    · intro sec member acc old
      split
      next yes =>
        cases eq : v.sections[sec.link]? with
        | none => unfold Result;intro _ h; contradiction
        | some tab =>
          apply use; intro _ _
          apply use; intro bytes pool
          split
          · apply use; intro _ _
            apply use; intro _ _
            exact done old
          next notSym =>
            apply use; intro rows _
            apply use; intro strings _
            apply done
            intro r hr
            apply (Array.mem_push.mp hr).elim (old _)
            intro same
            subst r
            have h6 : sec.kind=6 := by simpa [notSym] using yes
            exact ⟨sec,by simpa using member,h6,rfl,tab,eq,pool⟩
      · exact done old
  rcases acc with ⟨linked,syms⟩
  dsimp only
  split
  · apply use; intro worlds _
    apply use; intro states _
    exact done (fun _ he => by cases he; exact step)
  · exact done (fun _ he => by cases he; exact step)

attribute [local irreducible] core pathNameSource in
theorem linkedOrigin {src : ByteArray} {s : PathNameSource} (seen : pathNameSource src=.ok (some s))
    (r : PathNameRole) (hr : r ∈ s.linked) :
    ∃ sec ∈ s.view.sections, sec.kind=6 ∧ sec.file=r.extent ∧
      ∃ tab, s.view.sections[sec.link]?=some tab ∧ tab.file.bytes src=r.pool := by
  obtain ⟨f,id,view,_,_⟩ := actualRows seen
  have eligible' : eligible f src = false := by
    cases eq : eligible f src with
    | false => rfl
    | true =>
      unfold eligible at eq
      have absent : pathNameSource src = .ok none := by
        simp only [pathNameSource,id,pure_bind,eq,↓reduceIte];rfl
      rw [absent] at seen;cases seen
  rw [actual_core id eligible' view] at seen
  obtain ⟨sec,mem,kind,span,tab,hit,bytes⟩ := fromCore _ _ _ _ _ seen s rfl r hr
  exact ⟨sec,mem,kind,span,tab,hit,Except.ok.inj bytes⟩
end FixedOrigin.Normal
#print axioms FixedOrigin.Normal.linkedOrigin
