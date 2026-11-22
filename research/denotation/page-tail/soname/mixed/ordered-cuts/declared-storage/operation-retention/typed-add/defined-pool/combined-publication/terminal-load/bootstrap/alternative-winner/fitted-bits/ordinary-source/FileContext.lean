import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace EnrolledBootstrap
attribute [local instance] byteArrayLawfulBEq
theorem retain [BEq α] [LawfulBEq α] (read : ByteArray → Except String α) :
    (FileConsumer.retain name read).check src out = .ok () ↔
    ∃ x, read src = .ok x ∧ read out = .ok x := by
  by_cases eq : src = out
  · subst out
    cases s : read src <;> simp [FileConsumer.retain,s,bind,Except.bind,pure,Except.pure]
  · cases s : read src with
    | error e => simp [FileConsumer.retain,s,bind,Except.bind]
    | ok a =>
      cases t : read out with
      | error e => simp [FileConsumer.retain,s,t,eq,bind,Except.bind]
      | ok b =>
        by_cases same : b = a
        · subst b; simp [FileConsumer.retain,s,t,bind,Except.bind,pure,Except.pure]
        · have ne : (b == a) = false := beq_eq_false_iff_ne.mpr same
          simp [FileConsumer.retain,s,t,eq,ne,bind,Except.bind,same,throw]
theorem all (cs : List FileConsumer) :
    (cs.forM fun c => c.check src out) = .ok () ↔ ∀ c ∈ cs, c.check src out = .ok () := by
  induction cs with
  | nil => simp; rfl
  | cons c cs ih =>
    cases e : c.check src out with
    | error e => simp [List.forM_cons, e, bind, Except.bind]
    | ok u => cases u; simp [List.forM_cons, e, bind, Except.bind]; exact ih
theorem declined (denied : checkFileContext opts src r.1 = .error e) : acceptFile opts src r = .error e := by
  unfold acceptFile
  split <;> simp_all

theorem accepted (yes : checkFileContext opts src r.1 = .ok ()) : acceptFile opts src r = .ok ⟨r,yes⟩ := by
  unfold acceptFile
  split <;> simp_all

end EnrolledBootstrap
