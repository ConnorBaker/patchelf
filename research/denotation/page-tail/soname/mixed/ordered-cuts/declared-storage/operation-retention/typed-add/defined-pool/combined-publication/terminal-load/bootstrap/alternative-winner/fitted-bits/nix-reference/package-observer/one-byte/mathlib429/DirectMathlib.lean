import Mathlib.Data.List.Infix

namespace DirectMathlib

def pick (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :=
  ((List.finRange UInt8.size).map UInt8.ofFin).find? fun b =>
    b &&& mask == old &&& mask && !decide (key.data.toList <:+: (file.set i b).data.toList)

theorem feasible (file key : ByteArray) (i : Fin file.size) (old mask : UInt8) :
    (pick file key i old mask).isSome = true ↔ ∃ b, b &&& mask = old &&& mask ∧
      ¬key.data.toList <:+: (file.set i b).data.toList := by
  simp only [pick,List.isSome_find?,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨b,_,ok⟩; exact ⟨b,ok⟩
  · rintro ⟨b,ok⟩; exact ⟨b,List.mem_map.mpr ⟨b.toFin,List.mem_finRange _,rfl⟩,ok⟩
end DirectMathlib
