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

private theorem beforeKeys {a : Ready src e} {p : PathNameSource} {fresh : pathNameSource (emit src a.x.val)=.ok (some p)}
    {s : {x // pathNameSource src=.ok (some x) ∧ x.meaning=p.meaning ∧ MappedPathSet.policies x=MappedPathSet.policies p}}
    (h : sourceBefore a p fresh = .ok s) : needRows s.val = needRows p := by
  unfold sourceBefore at h
  split at h
  · rename_i c er
    cases h
    obtain rfl := Option.some.inj (Except.ok.inj (fresh.symm.trans c.newRead))
    exact eraseSelectors er
  · obtain ⟨⟨x,_⟩,_,h⟩ := bind_ok h
    cases x with
    | none => cases h
    | some x =>
      obtain ⟨⟨ok⟩,_,h⟩ := bind_ok h
      cases h
      exact ok.2.2.1

/-- Keep the actual erase/fit pairing and per-world positions. Fit uses exactly
the same pages for the ordered matched roles. Erasure may elect different pages. -/
theorem callbackSelectors (h : sourceModePairAt (force:=force) (src:=src) (text:=text) q valid v tableEq = .ok pair) :
    ∃ middle, pathNameSource (emit src q.b.x.val) = .ok (some middle) ∧
      orderedRole (fun r => needs r.rows) pair.1.worlds =
        orderedRole (fun r => needs r.rows) middle.worlds ∧
      orderedRole fitKey middle.worlds = orderedRole fitKey pair.2.1.worlds := by
  unfold sourceModePairAt at h
  obtain ⟨⟨middle,t,seen⟩,fit,h⟩ := bind_ok h
  obtain ⟨orig,before,h⟩ := bind_ok h
  cases h
  exact ⟨middle,seen.down.1,beforeKeys before,sameSelected fit⟩
end CacheFitImage.TwoMode
#print axioms CacheFitImage.TwoMode.callbackSelectors
