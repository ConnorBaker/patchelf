import Init.Data.BitVec.Lemmas

theorem retained_physical_readers {pa va pa' va' : BitVec w} :
    (pa' = pa ∧ pa' - va' = pa - va) ↔ (pa' = pa ∧ va' = va) := by
  constructor <;> rintro ⟨rfl,h⟩
  · exact ⟨rfl, (BitVec.sub_right_inj _).mp h⟩
  · exact ⟨rfl, (BitVec.sub_right_inj _).mpr h⟩
