import Preferred
import Infix
namespace Compatibility

theorem preferredSound (file key : ByteArray) (i : Fin file.size) (old mask b : UInt8)
    (h : CoreInfix.preferred file key i old mask = some b) :
    b &&& mask = old &&& mask ∧ FileByte.contains (file.set i b).data key.data = false := by
  simpa only [← FileByte.infix_iff,Bool.not_eq_true] using CoreInfix.preferredSound _ _ _ _ _ _ h

theorem preferredDomain (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :
    (CoreInfix.preferred file key i old mask).isSome = (FileByte.solve file.data key.data i old mask).isSome :=
  Bool.eq_iff_iff.mpr ((CoreInfix.available ..).trans (FileByte.feasible ..).symm)

end Compatibility
