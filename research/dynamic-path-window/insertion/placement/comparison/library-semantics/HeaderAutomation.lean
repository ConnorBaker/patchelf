import Std.WP
import Std.Tactic.Do
set_option experimental.vcgen true
open Std.WP
namespace HeaderTest
structure Header where
  fileSize : Nat
  memorySize : Nat
  flags : Nat

def Header.withFlags (h : Header) (flags : Nat) : Header := {h with flags}
def Header.withSize (h : Header) (fileSize : Nat) : Header := {h with fileSize}
@[vcgen_simp] theorem flags_update (h : Header) (flags : Nat) :
    (h.withFlags flags).flags = flags := rfl
@[vcgen_simp] theorem flags_size (h : Header) (size : Nat) :
    (h.withSize size).flags = h.flags := rfl
@[vcgen_simp] theorem size_update (h : Header) (size : Nat) :
    (h.withSize size).fileSize = size := rfl

def prepare (grow : Bool) (extra : Nat) : StateM Header Unit := do
  modify fun h => h.withFlags 6
  if grow then modify fun h => h.withSize (h.fileSize + extra)
  else modify fun h => h.withSize h.fileSize
  modify fun h => { h with memorySize := max h.memorySize h.fileSize }

theorem permissions (grow : Bool) (extra : Nat) :
    ⦃fun _ => True⦄ prepare grow extra ⦃fun _ h => h.flags = 6 ∧ h.fileSize ≤ h.memorySize⦄ := by
  vcgen [prepare]
  all_goals grind
#print axioms permissions
end HeaderTest
