import SharedRelativeChain
namespace SeparateConsumer
theorem test (offset remaining : Nat) : offset = offset := by
  induction offset, remaining using ElfDenotation.SharedRelativeChain.walk.induct (α := Unit) 16 <;> rfl
end SeparateConsumer
