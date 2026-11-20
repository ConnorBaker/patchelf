import Patchelf.Elf.StoredNeeded
open Patchelf.Elf Patchelf.Elf.ClassView
namespace SingleWindow

def accepts (pool : StringTable) (wanted : ByteArray) (i : Nat) : Bool :=
  pool.bytes[i+wanted.size]? == some 0 &&
  pool.bytes.toByteSlice i (i+wanted.size) == wanted.toByteSlice &&
  decide (pool.lookup i = some wanted)

theorem exact_old (pool : StringTable) (wanted : ByteArray) (s : Span) (i : Nat) :
    accepts pool wanted i = (StoredNeeded.Site.mk false s pool pool).matchesWindows i (wanted,wanted) := by
  cases h : pool.lookup i <;>
    simp [accepts,StoredNeeded.Site.matchesWindows,StoredNeeded.Site.names,h,Bool.and_assoc]
end SingleWindow
