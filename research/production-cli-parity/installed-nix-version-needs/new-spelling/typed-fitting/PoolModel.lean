import PhysicalSlot
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Research.PoolFactor
namespace Patchelf.Research.FittingSlot
theorem Wire.modelBytes (a : Accepted src text e mode) (w : Wire a) :
    encodeBody (putPool e a.pool ⟨rewritePathRange a.typed.dynstr.bytes a.start a.stop text⟩) =
      emit src a.words := by
  have hi : a.start + (a.stop-a.start) = a.stop := Nat.add_sub_of_le a.before.ordered
  have bytes := encode_pool_word src text e a.pool a.start (a.stop-a.start)
    a.typed.dynstr.toTable a.before.pool.inside w.content w.normalized w.sourcePool w.backed
    (by simpa only [hi] using a.before.bound) w.separated
  simpa only [hi] using bytes

end Patchelf.Research.FittingSlot
