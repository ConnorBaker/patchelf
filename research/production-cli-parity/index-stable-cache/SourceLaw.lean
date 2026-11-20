import Patchelf.Elf.ResolutionCache
namespace Patchelf.Elf.ResolutionCache
open StoredNeeded

theorem stable_useful (src : ByteArray) (e : ElfFile)
    (p : {p : StableRemoval // Licensed src p.words p.reads})
    (source : stableRemoval src e = .ok p) :
    removeStable src e = .ok (emit src p.val.words) ∧
    (emit src p.val.words).size = src.size ∧
    (∀ s ∈ p.val.reads, s.bytes (emit src p.val.words) = s.bytes src) ∧
    (∀ s ∈ [p.val.program,p.val.sectionRow,p.val.record],
      s.bytes (emit src p.val.words) = ⟨Array.replicate s.len 0⟩) := by
  refine ⟨?_,emit_size,?_,?_⟩
  · simp only [removeStable,source]; rfl
  · intro s hs; exact emit_read p.property hs
  · intro s hs
    apply emit_word p.property
    exact List.mem_map.mpr ⟨s,hs,rfl⟩

#print axioms stable_useful
end Patchelf.Elf.ResolutionCache
