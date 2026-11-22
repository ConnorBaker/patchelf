namespace CoreInfix

def choose (file key : ByteArray) (site : Fin file.size) (old mask : UInt8) : Option UInt8 :=
  ((List.finRange UInt8.size).map UInt8.ofFin).find? fun b =>
    decide (b &&& mask = old &&& mask ∧ ¬ key.data.toList <:+: (file.set site b).data.toList)

theorem feasible (file key : ByteArray) (site : Fin file.size) (old mask : UInt8) :
    (choose file key site old mask).isSome = true ↔
      ∃ b, b &&& mask = old &&& mask ∧ ¬ key.data.toList <:+: (file.set site b).data.toList := by
  simp only [choose,List.isSome_find?,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨b, _, h⟩; exact ⟨b,h⟩
  · rintro ⟨b,h⟩; exact ⟨b,List.mem_map.mpr ⟨b.toFin,List.mem_finRange _,rfl⟩,h⟩

end CoreInfix
#print axioms CoreInfix.feasible
