import StageData
open Patchelf Elf ClassView StoredNeeded Research Growth ClassWrites
namespace PoolAppend.Comparison
theorem exact_data (o : Source src text) (page tab sizeRow stop tag : Nat) :
    (o.computedStage page tab sizeRow stop tag).map (fun s => (s.delta,s.words)) =
      data o page tab sizeRow stop tag := by
  unfold Source.computedStage Source.prefix data
  dsimp only
  split
  · simp only [pure_bind]
    split
    · cases own : SymbolOwners.selections o.v src #[o.move] <;> rfl
    · rfl
  · rfl
end PoolAppend.Comparison
#print axioms PoolAppend.Comparison.exact_data
