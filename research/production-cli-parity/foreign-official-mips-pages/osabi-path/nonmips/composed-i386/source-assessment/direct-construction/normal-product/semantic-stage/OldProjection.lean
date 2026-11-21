import StageData
open Patchelf Elf ClassView StoredNeeded Research Growth ClassWrites
namespace PoolAppend.Comparison
private theorem admitted (v : View) (src : ByteArray) (moves : Array Move) :
    (SymbolOwners.admit v src moves).map Subtype.val=SymbolOwners.selections v src moves := by
  unfold SymbolOwners.admit
  split <;> rename_i h <;> exact h.symm

theorem exact_data (o : Source src text) (page tab sizeRow stop tag : Nat) :
    (o.computedStage page tab sizeRow stop tag).map (fun s => (s.delta,s.words)) =
      data o page tab sizeRow stop tag := by
  unfold Source.computedStage Source.prefix data
  dsimp only
  split
  next h =>
    obtain ⟨_,_,_,_,_,_⟩ := h
    simp only [pure_bind]
    split
    · rw [←admitted]
      cases SymbolOwners.admit o.v src #[o.move] <;> rfl
    · rfl
  · rfl
end PoolAppend.Comparison
#print axioms PoolAppend.Comparison.exact_data
