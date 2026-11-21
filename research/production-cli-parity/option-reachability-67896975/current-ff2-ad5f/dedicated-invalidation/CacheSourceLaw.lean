import Patchelf.Elf.ClassCacheInvalidation
namespace Patchelf.Elf.ClassView
open StoredNeeded

/-- Source acquisition plus its actual licence suffices for the actual local
    emitted bytes. Generic fresh NOTE re-election/public success is separate. -/
theorem cache_erasure_source_bytes
    (p : {p : CacheErasure // Licensed src p.words p.reads})
    (source : cacheErasure src = .ok p) :
    (cacheErasure src).map (fun q => q.val.output src) = .ok (p.val.output src) ∧
    (p.val.output src).size = src.size ∧
    (∀ r ∈ p.val.reads, r.bytes (p.val.output src) = r.bytes src) ∧
    (∀ r ∈ p.val.cells, r.bytes (p.val.output src) = ⟨Array.replicate r.len 0⟩) := by
  refine ⟨?_,emit_size,?_,?_⟩
  · rw [source]; rfl
  · intro r hr; exact emit_read p.property hr
  · intro r hr
    apply emit_word p.property
    exact List.mem_map.mpr ⟨r,hr,rfl⟩

#print axioms cache_erasure_source_bytes
end Patchelf.Elf.ClassView
