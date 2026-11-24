import WheelOperands
import FileRealization
import Roster
import Std.WP
open Std.WP Lean.Order
set_option experimental.vcgen true
open Editor Header Dynamic Acquisition FileReading
open private Image Reference Operand Image.ps Image.strtab Image.pool Image.operands Image.references
  Image.dynamicObjects Image.objectValues Image.editReads Reference.name Reference.toOperand Operand.role Operand.index
  Operand.width image readings pathRetirement assign hasProgram place keepDynamicObjects windows
  require Reference.mk Operand.mk Operand.offset observedAt from Editor.Dynamic
open private refsIn graph from Roster
open private role idx spelling from Resident
open private held from WheelOperands
namespace Wheel
deriving instance DecidableEq for Operand
theorem originalSpellings (v : Image) (src : ByteArray) {rs : List Reference}
    (h : Image.references v src = .ok rs) :
    ∀ r ∈ rs, StringPool.lookup (Image.pool v) (idx r) = .ok (spelling r) := by
  let post := fun (rs : List Reference) =>
    ∀ r ∈ rs, StringPool.lookup (Image.pool v) (idx r) = .ok (spelling r)
  have operands : ⦃True⦄ Image.operands v src ⦃fun _ => True; fun _ => True⦄ := by
    cases Image.operands v src <;> exact .intro (fun _ => trivial)
  have names (ops) : ⦃True⦄ refsIn (Image.pool v) ops ⦃post; fun _ => True⦄ := by
    cases eq : refsIn (Image.pool v) ops with
    | error err => exact .intro (fun _ => trivial)
    | ok rs => exact .intro (fun _ => ((graph ..).mp eq).2)
  have law : ⦃True⦄ Image.references v src ⦃post; fun _ => True⦄ := by
    change ⦃True⦄ (Image.operands v src >>= refsIn (Image.pool v)) ⦃post; fun _ => True⦄
    vcgen [operands,names]
  have held := law.1 True.intro
  rw [h] at held
  exact held
end Wheel
#print axioms Wheel.originalSpellings
