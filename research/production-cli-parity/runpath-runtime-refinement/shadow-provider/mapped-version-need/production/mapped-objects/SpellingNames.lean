import StringReads
import Patchelf.Elf.NeededSpelling
namespace Patchelf.Elf.NeededReplacement
open StoredNeeded ClassView Patchelf.Research.VerdefPath
/-- The actual selected first-NUL lookup survives all simultaneous source-licensed writes,
    including when a written byte is inside its support but agrees with the demanded byte. -/
theorem spellBytes_lookup {src : ByteArray} {writes : Words} {reads : List Span}
    (h : Licensed src writes reads) (pool : Span) (valid : pool.pos+pool.len ≤ src.size)
    (read : (StringTable.mk (pool.bytes src)).lookup off = some name)
    (watched : (⟨pool.pos+off,name.size+1⟩ : Span) ∈ reads) :
    (StringTable.mk (pool.bytes (emit src writes))).lookup off = some name := by
  let support : Span := ⟨pool.pos+off,name.size+1⟩
  have hits : support ∈ reads := watched
  have keep := (spellBytes_useful h).2.1 support hits
  have plen : (pool.bytes src).size = pool.len := by
    simp [Span.bytes]; omega
  have bound := (lookup_support read).1
  rw [plen] at bound
  have supp : support.pos+support.len ≤ src.size := by dsimp [support]; omega
  have size : (pool.bytes (emit src writes)).size = pool.len := by
    simp [Span.bytes]; omega
  apply lookup_replay read (by rw [size]; exact bound)
  intro j hj1 hj2
  rw [pool_byte pool (by simpa using valid) _ (by omega),pool_byte pool valid _ (by omega)]
  have idx : j-off < support.len := by dsimp [support]; omega
  have eq := congrArg (fun a : ByteArray => a[j-off]?) keep
  change (support.bytes (emit src writes))[j-off]? = (support.bytes src)[j-off]? at eq
  rw [pool_byte support (by simpa using supp) _ idx,pool_byte support supp _ idx] at eq
  have addr : support.pos + (j-off) = pool.pos+j := by dsimp [support]; omega
  simpa [addr] using eq
end Patchelf.Elf.NeededReplacement

namespace Patchelf.Elf.NeededReplacement

attribute [local irreducible] MappedRequirements.elect foreignStored finishWith retainForeignOperands
  StoredNeeded.noRuntimeCache StoredNeeded.interpret effectivePairs ClassView.replaceSlot checkObservation

private theorem foreignWith_primary (ran : foreignReplace src pairs page = .ok out)
    (alternative : MappedRequirements.Source → Observation → Except String ByteArray) :
    foreignWith src pairs page alternative = .ok out := by
  unfold foreignReplace foreignWith at ran
  unfold foreignWith
  simp only [Bind.bind,Except.bind] at ran ⊢
  cases hs : MappedRequirements.elect src with
  | error _ => simp only [hs] at ran; contradiction
  | ok selection =>
    simp only [hs] at ran ⊢
    split at ran
    · exact ran
    · cases selection with
      | none => cases ran
      | some role =>
        dsimp only at ran ⊢
        cases hcache : (StoredNeeded.noRuntimeCache src.size).run src with
        | error _ => simp only [hcache] at ran; cases ran
        | ok _ =>
          simp only [hcache] at ran ⊢
          cases hread : StoredNeeded.interpret src with
          | error _ => simp only [hread] at ran; cases ran
          | ok _ =>
            simp only [hread] at ran ⊢
            split at ran
            · exact ran
            · cases ran

theorem foreignReplaceWithSpelling_primary (ran : foreignReplace src pairs page = .ok out) :
    foreignReplaceWithSpelling src pairs page = .ok out := foreignWith_primary ran _

end Patchelf.Elf.NeededReplacement

#print axioms Patchelf.Elf.NeededReplacement.spellBytes_lookup
#print axioms Patchelf.Elf.NeededReplacement.foreignReplaceWithSpelling_primary
