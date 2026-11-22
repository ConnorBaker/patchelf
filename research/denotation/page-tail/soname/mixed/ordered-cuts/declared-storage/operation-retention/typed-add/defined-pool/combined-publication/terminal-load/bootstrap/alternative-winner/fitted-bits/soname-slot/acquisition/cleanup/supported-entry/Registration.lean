import Patchelf.CLI.Flags
open Patchelf Elf ClassView CLI
namespace RegisteredSupport
attribute [local instance] byteArrayLawfulBEq

/-- The hints come from the current candidate. Empty and failed acquisitions
    simply offer no physical spans at the placement stage. -/
theorem candidate (read : ByteArray → Except String (α × List Span)) [BEq α] :
    ((FileConsumer.withReads label read).prepare src).1 out =
      ((read out).toOption.map Prod.snd).getD [] := by
  by_cases h : out = src <;> simp [FileConsumer.withReads,h]

theorem accepted [BEq α] [LawfulBEq α] (read : ByteArray → Except String (α × List Span)) :
    (FileConsumer.withReads label read).check src out = .ok () ↔
      ∃ x a b, read src = .ok (x,a) ∧ read out = .ok (x,b) := by
  by_cases eq : out = src
  · subst out
    cases h : read src with
    | error e => simp [FileConsumer.check,FileConsumer.withReads,h,bind,Except.bind]
    | ok pair =>
      rcases pair with ⟨value,reads⟩
      simp [FileConsumer.check,FileConsumer.withReads,h,bind,Except.bind,pure,Except.pure]
  · cases s : read src with
    | error e => simp [FileConsumer.check,FileConsumer.withReads,s,bind,Except.bind]
    | ok old =>
      cases t : read out with
      | error e => simp [FileConsumer.check,FileConsumer.withReads,s,t,eq,bind,Except.bind]
      | ok now =>
        rcases old with ⟨before,a⟩; rcases now with ⟨after,b⟩
        by_cases same : before = after
        · subst after; simp [FileConsumer.check,FileConsumer.withReads,s,t,eq,bind,Except.bind,pure,Except.pure]
        · simp [FileConsumer.check,FileConsumer.withReads,s,t,eq,Ne.symm same,bind,Except.bind,throw]
end RegisteredSupport
#print axioms RegisteredSupport.candidate
#print axioms RegisteredSupport.accepted
