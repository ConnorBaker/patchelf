import Patchelf.Elf.StoredNeeded
open Patchelf.Elf.ClassView
namespace Patchelf.Elf.StoredNeeded
theorem eq_run (x y : Q α) (h : ∀ s, x.run s = y.run s) : x = y := by
  cases x; cases y; congr; exact funext h
instance queryLawful : LawfulMonad Q := by
  refine LawfulMonad.mk' Q ?_ ?_ ?_
  · intro α x; apply eq_run; intro s
    change (thenQ x (fun a => give (id a))).run s = x.run s
    cases e : x.run s <;> simp [thenQ, e, give, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · intro α β a k; apply eq_run; intro s
    change (thenQ (give a) k).run s = (k a).run s
    cases e : (k a).run s <;> simp [thenQ,give,e,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · intro α β γ x f g; apply eq_run; intro s
    change (thenQ (thenQ x f) g).run s = (thenQ x (fun a => thenQ (f a) g)).run s
    cases e : x.run s with
    | error _ => simp [thenQ,e,Bind.bind,Except.bind]
    | ok a =>
      cases u : (f a.1).run s with
      | error _ => simp [thenQ,e,u,Bind.bind,Except.bind]
      | ok b => cases v : (g b.1).run s <;> simp [thenQ,e,u,v,Bind.bind,Except.bind,Pure.pure,Except.pure,List.append_assoc]
end Patchelf.Elf.StoredNeeded
