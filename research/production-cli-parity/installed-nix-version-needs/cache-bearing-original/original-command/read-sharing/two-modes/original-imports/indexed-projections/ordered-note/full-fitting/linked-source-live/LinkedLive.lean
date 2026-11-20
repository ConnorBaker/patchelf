import EraseLive
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection
open CacheFitImage
namespace CacheRoles
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

/-- Extract only evidence already enrolled by the actual erase-side producer.
    The whole pool authority is confined to this erase leg. -/
theorem linkedVersionSpans_live
    {out : {initial // PathVersionNeeds.sectionsWith MappedPathSet.versionNameSpans (emit src ws) v = .ok initial}}
    (seen : linkedVersionSpans src ws v valid = .ok out) :
    ∀ r ∈ roots v (fun i => field src ws v.format v.format.sectionTable (v.shBase i) .info),
      ∃ pool, r.linked = some (3,pool) ∧ Licensed src ws [pool] ∧ LiveRoot src ws v.format r := by
  unfold linkedVersionSpans at seen
  dsimp only at seen
  generalize collected : collectCommon (rootResult MappedPathSet.versionNameSpans src ws v.format
    (poolPlan MappedPathSet.versionNameSpans src ws v.format)
    "cache compaction changes a version provider row")
    (roots v (fun i => field src ws v.format v.format.sectionTable (v.shBase i) .info)) = checked at seen
  cases checked with
  | error e => simp [bind,Except.bind] at seen
  | ok common =>
    obtain ⟨common,before,after⟩ := common
    cases common with
    | error e => simp [marked,bind,Except.bind] at seen
    | ok values =>
      intro r hr
      obtain ⟨q,hq⟩ := collectCommon_ok_each collected r hr
      obtain ⟨ds,hd⟩ := mapM_ok_each before r hr
      exact poolRoot_live hq (q.property.1.symm.trans hd)
end CacheRoles
#print axioms CacheRoles.linkedVersionSpans_live
