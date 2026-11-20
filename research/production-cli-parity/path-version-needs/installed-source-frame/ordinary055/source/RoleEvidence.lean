import SelectedCollect
import SonameProjection
open Patchelf.Elf Patchelf.Elf.ClassView
namespace Patchelf.Elf.ClassView.RuntimePathStop
abbrev RoleJudge (L R : Array (Nat × Nat) → PathStrings → α) :=
  (valueCell : Nat → Except String Span) → (pool other : ByteArray) → (rows next : Array (Nat × Nat)) → (old new : PathStrings) →
  pathRoleStrings pool rows = .ok old → pathRoleStrings other next = .ok new →
  Except String (PLift (L rows old = R next new))

def compareRole {α : Type} [DecidableEq α] (L R : Array (Nat × Nat) → PathStrings → α) : RoleJudge L R :=
  fun _ _ _ r q a b _ _ => Patchelf.Research.Soname.demand (L r a = R q b) "changed path role"
end Patchelf.Elf.ClassView.RuntimePathStop
