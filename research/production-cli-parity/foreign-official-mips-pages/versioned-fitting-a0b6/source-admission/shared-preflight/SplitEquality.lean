import SlotSplit
namespace Patchelf.Elf.ClassView
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option pp.proofs false
set_option pp.deepTerms false
set_option pp.maxSteps 60
private theorem step {x : Except String α} {f g : α → Except String β} (h : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) := congrArg (fun k => x >>= k) (funext h)
private theorem acrossIf (P : Prop) [Decidable P] (a b : Except String α) (k : α → Except String β) :
    ((if P then a else b) >>= k) = (if P then a >>= k else b >>= k) := by split <;> rfl
private theorem abort (e : String) (k : α → Except String β) :
    ((throw e : Except String α) >>= k) = throw e := rfl
theorem split_equal (src text : ByteArray) (force : Bool) (page : Nat) (needed : Option ByteArray) (mips : Bool) :
    Staged.replaceSlot src text force page needed mips = replaceSlot src text force page needed mips := by
  unfold Staged.replaceSlot Staged.prepareSlot Staged.prepareAt replaceSlot
  simp only [bind_assoc,pure_bind]
  simp only [acrossIf,bind_assoc,pure_bind,abort]
  apply step; intro v; dsimp only
  apply step; intro dyn; dsimp only
  apply step; intro pool; dsimp only
  apply step; intro ds; dsimp only
  apply step; intro dy; dsimp only
  apply step; intro rows; dsimp only
  apply step; intro i; dsimp only
  cases old : (StringTable.mk (pool.file.bytes src)).lookup
      (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value) <;>
    cases needed <;> dsimp only <;> simp only [acrossIf,bind_assoc,pure_bind,abort]

  all_goals rfl
end Patchelf.Elf.ClassView
