import SingleSource
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded
namespace SingleSource
theorem Project.refs (q : Project src raw force) :
    (StringTable.mk (q.p.area.bytes (image q.p src))).lookup q.p.base.pool.size =
        some (InterpSection.visible raw) ∧
    ∀ r : Nat × Nat, pathStringTag r.1=true → ∀ name,
      (StringTable.mk q.p.base.pool).lookup r.2=some name →
      (StringTable.mk (q.p.area.bytes (image q.p src))).lookup (changes q.p raw r).2=some name := by
  rw [q.first.wire]
  refine ⟨StringTable.lookup_of_stored_bytes _ _ _ (PoolAppend.countedTail _ _),?_⟩
  intro ⟨t,i⟩ ht name before
  have h5 : t ≠ 5 := fun eq => by subst t; contradiction
  have h10 : t ≠ 10 := fun eq => by subst t; contradiction
  simpa [changes,PoolReferents.relocated,h5,h10] using
    Research.ProductionInsertion.retained_pool_read q.p.base.pool (raw.push 0) i name before

end SingleSource
