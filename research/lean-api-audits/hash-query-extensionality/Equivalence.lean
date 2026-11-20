import Hash
import Patchelf.Elf.SymbolLookup

namespace ElfDenotation.SymbolHash
namespace HistoricalEquality
namespace New
export Patchelf.Elf.SymbolLookup (SysV GNU Name pointerWalk gnuWalk sysvHash gnuHash)
end New

def sysv (t : SysV) : New.SysV := ⟨t.count, t.buckets, t.bucket, t.chain⟩
def gnu (t : GNU) : New.GNU := ⟨t.count, t.first, t.buckets, t.bloomWords, t.shift, t.bloom, t.bucket, t.chain⟩

theorem pointer (n : Nat) (next : Nat → Nat) (test : Nat → Bool) (fuel i : Nat) :
    pointerWalk n next test fuel i = New.pointerWalk n next test fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih => simp only [pointerWalk, New.pointerWalk, ih]

theorem sysv_lookup (t : SysV) (names : Nat → Name) (test : Nat → Bool) (q : Name) :
    t.lookup names test q = (sysv t).lookup names test q := by
  unfold SysV.lookup Patchelf.Elf.SymbolLookup.SysV.lookup
  simp only [sysv, pointer]
  rfl

theorem walk (t : GNU) (names : Nat → Name) (test : Nat → Bool) (q : Name)
    (h : UInt32) (fuel i : Nat) :
    gnuWalk t names test q h fuel i = New.gnuWalk (gnu t) names test q h fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [gnuWalk, New.gnuWalk, ih, gnu]
    rfl

theorem gnu_lookup (t : GNU) (names : Nat → Name) (test : Nat → Bool) (q : Name) :
    t.lookup names test q = (gnu t).lookup names test q := by
  unfold GNU.lookup Patchelf.Elf.SymbolLookup.GNU.lookup
  simp only [walk]
  rfl

end HistoricalEquality
end ElfDenotation.SymbolHash
