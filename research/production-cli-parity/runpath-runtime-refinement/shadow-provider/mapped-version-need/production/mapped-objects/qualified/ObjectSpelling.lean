import ObjectRole
namespace Patchelf.Elf.NeededReplacement
open ClassView StoredNeeded MappedRequirements

/-- On an elected source, the actual spelling constructor succeeds, writes the
    requested words, and returns the same declared object observations when
    read at the previously derived table bindings and page map. -/
theorem spelling_objects_useful (old text : ByteArray) (role : Source)
    (source : elect src = .ok (some role))
    (materials : spellingMaterials src old text role = .ok (ws,reads))
    (licensed : Licensed src ws reads) (covered : spellingObjectsCovered src role ws = true) :
    ∃ out, (do let (w,r) ← spellingMaterials src old text role; spellBytes src w r) = .ok out ∧
      (∀ w ∈ ws, w.1.bytes out = w.2) ∧
      ∀ v, objectValues v out role.layers role.objects = .ok role.objectData := by
  obtain ⟨ran,_,written⟩ := spellBytes_useful licensed
  refine ⟨emit src ws, ?_,written,?_⟩
  · simp [materials,ran,Bind.bind,Except.bind]
  · intro v
    exact (covered_data covered v).trans (elected_source source).2.2.2

end Patchelf.Elf.NeededReplacement
#print axioms Patchelf.Elf.NeededReplacement.spelling_objects_useful
