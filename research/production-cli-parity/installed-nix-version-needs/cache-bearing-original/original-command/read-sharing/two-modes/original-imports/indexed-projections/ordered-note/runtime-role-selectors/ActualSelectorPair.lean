import FittedRoleKeys
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles CacheRoleMode Patchelf.Research ProducerRows
namespace CacheFitImage.TwoMode

private theorem sameSelected (read : selectSchedulesMode force src text xs ys v lx ly vx vy = .ok pair) :
    orderedRole fitKey pair.1.worlds = orderedRole fitKey pair.2.1.worlds := by
  unfold selectSchedulesMode at read
  iterate 5 obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨ws,h,read⟩ := bind_ok read
  cases read
  apply pairedKeys (h:=h)
  intro l i r t result seen
  obtain ⟨⟨changed⟩,_,_⟩ := bind_ok seen
  rw [changed,retagNeeds]

/-- Keep the actual erase/fit pairing and per-world positions. Fit uses exactly
the same pages for the ordered matched roles. Erasure may elect different pages. -/
theorem callbackSelectors (h : sourceModePairAt (force:=force) (src:=src) (text:=text) q valid v tableEq = .ok pair) :
    ∃ middle, pathNameSource (emit src q.b.x.val) = .ok (some middle) ∧
      orderedRole (fun r => needs r.rows) pair.1.worlds =
        orderedRole (fun r => needs r.rows) middle.worlds ∧
      orderedRole fitKey middle.worlds = orderedRole fitKey pair.2.1.worlds := by
  unfold sourceModePairAt at h
  obtain ⟨c,er,h⟩ := bind_ok h
  obtain ⟨⟨old,new,agree⟩,fit,h⟩ := bind_ok h
  cases h
  obtain rfl := Option.some.inj (Except.ok.inj (agree.down.1.symm.trans c.newRead))
  exact ⟨_,c.newRead,eraseSelectors er,sameSelected fit⟩
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.callbackSelectors
