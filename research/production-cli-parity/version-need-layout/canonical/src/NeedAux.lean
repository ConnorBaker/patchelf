import NeedLayout
import NeedArray
import NeedRecord

namespace Patchelf.Research.NeedCanonical
open Elf

/-- The materialized list uses its record widths for successive displacements. -/
theorem materialized_links (enc : β → ByteArray) (next : β → UInt32) (f : α → Bool → β)
    (xs : List α) (stop : ∀ x ∈ xs, next (f x false) = 0)
    (step : ∀ x ∈ xs, next (f x true) ≠ 0 ∧ (next (f x true)).toNat = (enc (f x true)).size) :
    Decode.PackedLinks enc next (materialize f xs) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => exact stop x (by simp)
    | cons y ys =>
      obtain ⟨positive,width⟩ := step x (by simp)
      exact ⟨positive,width,ih (fun z hz => stop z (List.mem_cons_of_mem _ hz))
        (fun z hz => step z (List.mem_cons_of_mem x hz))⟩

theorem auxBytes_size (xs : Array Vernaux) : (auxBytes xs).size = xs.size * 16 := by
  simpa [auxBytes,canonicalAux_size] using writeArray_size_of_uniform Vernaux.write 16 Vernaux.write_size (canonicalAux xs)

theorem readAux (pre post : ByteArray) (xs : Array Vernaux) :
    Decode.decodeVernauxChain (pre ++ auxBytes xs ++ post) pre.size xs.size = canonicalAux xs := by
  rw [auxBytes,writeArray_pack]
  unfold Decode.decodeVernauxChain
  refine Eq.trans ?_ Array.toArray_toList
  apply Decode.decodeChain_packed
  · exact fun a _ before after => NeedRecord.aux_at before after a
  · simp only [canonicalAux, List.toList_toArray]
    apply materialized_links
    · intros; rfl
    · intro x _; exact ⟨by change (16 : UInt32) ≠ 0; decide, (Vernaux.write_size _).symm⟩
  · simp [canonicalAux_size]
  · intro h
    simpa [canonicalAux_size] using congrArg List.length h

theorem aux_meaning (xs : Array Vernaux) : (canonicalAux xs).map auxMeaning = xs.map auxMeaning := by
  apply Array.toList_inj.mp
  simpa only [Array.toList_map,canonicalAux,List.toList_toArray] using
    map_materialize (fun (a : Vernaux) more => {a with vna_next := if more then 16 else 0}) auxMeaning auxMeaning
      (fun _ _ => rfl) xs.toList

end Patchelf.Research.NeedCanonical
