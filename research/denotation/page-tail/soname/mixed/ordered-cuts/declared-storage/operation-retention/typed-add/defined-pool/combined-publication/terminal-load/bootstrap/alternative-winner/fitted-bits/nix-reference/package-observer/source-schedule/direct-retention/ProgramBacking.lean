import Patchelf.Elf.ClassPlacement
namespace Patchelf.Research.SonameAllocation
open Elf ClassView

theorem planned_backing (v : View) (dst : ByteArray) (size : Nat) (prog : Nat → Slot → Nat)
    (sizes : dst.size = size) (fields : ∀ i < v.segments.size,
      v.format.field dst v.format.program (v.phBase i) = prog i) (va len : Nat) :
    v.backing dst va len = v.backingWith size prog va len := by
  have bindSame {α β : Type} {x y : Except String α} (k : α → Except String β)
      (eq : x = y) : (x >>= k) = (y >>= k) := congrArg (· >>= k) eq
  unfold View.backing
  rw [sizes]
  apply bindSame
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  apply List.forIn'_congr rfl rfl
  intro i hi a
  simp only [fields i (by simpa using hi)]

end Patchelf.Research.SonameAllocation
