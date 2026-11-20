import Patchelf.Elf.StoredNeeded
namespace Patchelf.Elf.StoredNeeded
theorem bind_read {q : Q α} {k : α → Q β} :
    (q >>= k).run src = .ok (b,ss) ↔
    ∃ a xs ys, q.run src = .ok (a,xs) ∧ (k a).run src = .ok (b,ys) ∧ ss = xs ++ ys := by
  cases first : q.run src with
  | error e => simp [Bind.bind,thenQ,first,Except.bind]
  | ok pair =>
    obtain ⟨a,xs⟩ := pair
    cases second : (k a).run src with
    | error e => simp [Bind.bind,thenQ,first,second,Except.bind]
    | ok pair =>
      obtain ⟨v,ys⟩ := pair
      simp [Bind.bind,thenQ,first,second,Except.bind,Pure.pure,Except.pure]
      grind
theorem lift_read (e : Except String α) :
    (liftE e).run src = .ok (v,xs) ↔ e = .ok v ∧ xs = [] := by
  cases e <;> simp [liftE,fail,Pure.pure,give,eq_comm]
end Patchelf.Elf.StoredNeeded
