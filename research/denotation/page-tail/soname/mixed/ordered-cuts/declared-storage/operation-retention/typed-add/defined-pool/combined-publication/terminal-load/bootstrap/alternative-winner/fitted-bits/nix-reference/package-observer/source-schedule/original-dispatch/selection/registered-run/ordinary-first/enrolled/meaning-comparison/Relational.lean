import Laws
theorem independent_direct : PackageSet.Denotes src out raw ↔ FrozenSet.Denotes src out raw := by
  have one (p : Unit → Prop) : (∃ u, p u) ↔ p () := ⟨fun ⟨(),h⟩ => h, fun h => ⟨(),h⟩⟩
  unfold PackageSet.Denotes
  conv => lhs; whnf
  simp only [FrozenSet.Denotes, exists_and_left,one]
  rfl
#print axioms independent_direct
