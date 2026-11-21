import Patchelf.Elf.ClassPlacement
namespace Patchelf.Research.Growth
theorem relative_same (addr relative word : Nat) (fit : relative < 256^word) :
    ((addr+relative)%(256^word)+256^word-addr%(256^word))%(256^word)=relative := by
  let n := 256^word
  have pos : 0<n := Nat.pow_pos (by decide)
  have bound := Nat.le_of_lt (Nat.mod_lt addr pos)
  change ((addr+relative)%n+n-addr%n)%n=relative
  rw [Nat.add_sub_assoc bound,Nat.mod_add_mod]
  have cancel : (addr + (n-addr%n))%n=0 := by
    rw [← Nat.mod_add_mod addr n (n-addr%n)]
    have eq : addr%n + (n-addr%n)=n := by omega
    rw [eq,Nat.mod_self]
  rw [Nat.add_right_comm,←Nat.mod_add_mod (addr + (n-addr%n)) n relative,cancel,Nat.zero_add,Nat.mod_eq_of_lt fit]
end Patchelf.Research.Growth
