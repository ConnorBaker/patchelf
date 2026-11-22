import CoreInfix
namespace CoreInfix

def preferred (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :=
  (file[i] :: (List.finRange UInt8.size).map UInt8.ofFin).find? fun b =>
    decide (b &&& mask = old &&& mask ∧ ¬ key.data.toList <:+: (file.set i b).data.toList)

theorem preferredSound (file key : ByteArray) (i : Fin file.size) (old mask b : UInt8)
    (h : preferred file key i old mask = some b) :
    b &&& mask = old &&& mask ∧ ¬ key.data.toList <:+: (file.set i b).data.toList := by
  simpa only [decide_eq_true_eq] using List.find?_some h

theorem available (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :
    (preferred file key i old mask).isSome = true ↔
      ∃ b, b &&& mask = old &&& mask ∧ ¬ key.data.toList <:+: (file.set i b).data.toList := by
  rw [preferred,List.find?_cons]
  split
  · rename_i h
    exact iff_of_true rfl ⟨_,of_decide_eq_true h⟩
  · exact feasible file key i old mask

end CoreInfix
