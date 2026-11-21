import JoinedObjects
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image
private theorem bind_ok {a : Except String α} {f : α → Except String β}
    (h : (a >>= f) = .ok b) : ∃ x, a=.ok x ∧ f x=.ok b := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

theorem SingleSource.electedView {s : PathNameSource} (h : pathNameSource b=.ok (some s)) :
    view b=.ok s.view := by
  cases hi : identify (b.extract 0 16) with
  | error e => simp [pathNameSource,hi,pure,Except.pure] at h
  | ok f =>
    cases hc : (!(f.wide && !f.msb) || decide (b.size < f.header.size) ||
        f.field b f.header 0 .machine != 183 || f.field b f.header 0 .kind != 3) with
    | true =>
      simp only [pathNameSource,hi,pure_bind,hc,↓reduceIte] at h
      cases h
    | false =>
      simp only [pathNameSource,hi,pure_bind,hc,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨v,hv,h⟩ := bind_ok (a := view b) h
      obtain ⟨a,_,h⟩ := bind_ok h
      rcases a with ⟨l,syms⟩
      split at h
      · obtain ⟨w,_,h⟩ := bind_ok h
        obtain ⟨z,_,h⟩ := bind_ok h
        cases h
        exact hv
      · cases h
        exact hv
