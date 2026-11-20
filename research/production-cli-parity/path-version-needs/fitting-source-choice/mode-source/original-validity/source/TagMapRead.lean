import ModeImage
open Patchelf Patchelf.Elf
namespace OriginalComparison.ModeImage

theorem dynamic_map (f : DynEntry → DynEntry)
    (stops : ∀ d, (f d).tag = .null ↔ d.tag = .null)
    (src dst : ByteArray) (a b n : Nat)
    (entries : ∀ i, i < n → Decode.decodeDynEntry dst (b+i*16) =
      f (Decode.decodeDynEntry src (a+i*16))) :
    Decode.decodeDynamic dst b n = (Decode.decodeDynamic src a n).map f := by
  have loop : ∀ i acc, Decode.decodeDynamicLoop dst b n i (acc.map f) =
      (Decode.decodeDynamicLoop src a n i acc).map f := by
    intro i acc
    generalize hk : n-i = k
    induction k generalizing i acc with
    | zero =>
      have endAt : i ≥ n := by omega
      simp [Decode.decodeDynamicLoop,endAt]
    | succ k ih =>
      have live : i < n := by omega
      rw [Decode.decodeDynamicLoop,Decode.decodeDynamicLoop]
      simp only [Nat.not_le.mpr live, dite_false, Layout.dynEntrySize, entries i live]
      rw [← Array.map_push]
      by_cases stop : (Decode.decodeDynEntry src (a+i*16)).tag = .null
      · rw [stop, (stops _).mpr stop]
      · have next := mt (stops _).mp stop
        split <;> rename_i ht
        · exact False.elim (next ht)
        · exact ih (i+1) _ (by omega)
  simpa only [Decode.decodeDynamic, Array.map_empty] using loop 0 #[]
end OriginalComparison.ModeImage
