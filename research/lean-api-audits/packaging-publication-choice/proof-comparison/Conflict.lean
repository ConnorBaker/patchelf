import PackageDecision
import AppReference
open Patchelf.Elf Patchelf.CLI Patchelf.Elf.ClassView Patchelf.Research
namespace PackageDecision
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

theorem policy_result (width : key.size = 32) (enrolled : PackageWatch.scan src key = true)
    (nonempty : regions.isEmpty = false)
    (initial : Apps.observe src regions = .ok rows)
    (registered : PackageWatch.policy key expected regions src = .ok check)
    (read : Apps.observe final regions = .ok rows)
    (world : (page,values) ∈ rows) (kept : key ∈ values) :
    check final = if expected then .ok () else .error "final Nix reference membership differs" := by
  have mem := PackageWatch.present_of_app width read world kept
  unfold PackageWatch.policy at registered
  simp [width, enrolled, nonempty, initial, need, bind, Except.bind, pure, Except.pure] at registered
  subst check
  cases expected <;> simp [read, mem] <;> rfl

example : decide (((Except.error "retained application bytes changed" : Except String Unit).isOk) = true) =
    decide (((Except.error "final Nix reference membership differs" : Except String Unit).isOk) = true) := rfl
end PackageDecision
#print axioms PackageDecision.policy_result
