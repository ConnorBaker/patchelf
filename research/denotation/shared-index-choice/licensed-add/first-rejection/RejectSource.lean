import Refused
import SelectorKeys
import ObjectAcquisition
import Elected
import FixedFile
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded
namespace StoredReadIndex
private local instance : StoredSections.RowRequest := ⟨fun arg refs =>
  ⟨(observePathRole refs).retained,#[(29,some
    (appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg))]⟩⟩

def rejectAt (src arg : ByteArray) (ws : Words) (n : Nat) : Except String
    (PLift (retainChanged src (emit src ws) ≠ .ok ())) := do
  let ⟨pe,parsed⟩ ← marked ((parse src).mapError parseErrorMessage)
  have parseOk : parse src = .ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let ⟨none,free⟩ ← marked (ResolutionCache.cacheOwner src pe.elf) | throw "cached object comparison"
  let r ← StoredDispatch.resolve src ws arg
  let ⟨m⟩ ← NonemptyObjects.metadataAt src ws r.original
  let ⟨os,roster⟩ ← marked (pathObjects src r.original)
  let some ⟨obj,nth⟩ := os[n]?.attach | throw "no declared object at position"
  let some ⟨area,owned⟩ := obj.file.attach | throw "no file payload"
  if diff : PoolIndex.window src ws area = area.bytes src then throw "retained object data agrees"
  else return ⟨reject_changed parseOk free r.before roster nth owned (by rwa [← PoolIndex.window_image]) (by
    intro t fresh
    have same := Option.some.inj (Except.ok.inj (fresh.symm.trans r.after))
    subst t
    exact (NonemptyObjects.objectLocations _ _ r.selectors.view r.selectors.linked
      (StoredPreflight.keys r.selectors) m).1.trans roster)⟩

end StoredReadIndex
#print axioms StoredReadIndex.rejectAt
