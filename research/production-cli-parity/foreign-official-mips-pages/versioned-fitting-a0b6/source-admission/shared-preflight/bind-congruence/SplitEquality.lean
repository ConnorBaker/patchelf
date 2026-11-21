import SlotSplit
namespace Patchelf.Elf.ClassView
set_option maxHeartbeats 4000000
private theorem step {x : Except String α} {f g : α → Except String β} (h : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) := congrArg (fun k => x >>= k) (funext h)
private theorem chain {x : Except String α} {f : α → Except String β}
    {k : β → Except String γ} {g : α → Except String γ} (h : ∀ a, (f a >>= k) = g a) :
    ((x >>= f) >>= k) = (x >>= g) := (bind_assoc x f k).trans (step h)
private theorem sides {P : Prop} [Decidable P] {a b : Except String α} {k : α → Except String β}
    {c d : Except String β} (l : (a >>= k) = c) (r : (b >>= k) = d) :
    ((if P then a else b) >>= k) = (if P then c else d) := by split <;> assumption
theorem split_equal (src text : ByteArray) (force : Bool) (page : Nat) (needed : Option ByteArray) (mips : Bool) :
    Staged.replaceSlot src text force page needed mips = replaceSlot src text force page needed mips := by
  unfold Staged.replaceSlot Staged.prepareSlot Staged.prepareAt replaceSlot
  iterate 7 (apply chain <;> intro)
  rename_i v dyn pool ds dy rows i
  dsimp only
  cases old : (StringTable.mk (pool.file.bytes src)).lookup
      (v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .value) <;>
    cases needed <;> dsimp only
  all_goals
    repeat' first | rfl | (apply chain <;> intro) | apply sides | (apply step <;> intro)
end Patchelf.Elf.ClassView
