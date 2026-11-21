import Wire
open Patchelf.Elf
namespace RetagValidity
theorem declaredOfWire (b : ByteArray) (e : ElfFile) (d s : Option StringTable)
    (ok : validateImageSections b e false d s = .ok ()) :
    Declared b.size e.header (Decode.decodeShdrs b e.header.shoff.val e.header.shnum.toNat) := by
  let rows := Decode.decodeShdrs b e.header.shoff.val e.header.shnum.toNat
  change Declared b.size e.header rows
  unfold validateImageSections at ok
  dsimp only at ok
  split at ok
  · contradiction
  next fit =>
    refine ⟨by exact Bool.eq_false_iff.mpr fit, ?_⟩
    by_cases a : declaredSectionsDisjoint rows <;> by_cases t : declaredTableDisjoint e.header rows
    · exact ⟨a,t⟩
    all_goals
      change validateElfFileWithSupport e (decide (declaredSectionsDisjoint rows),
        decide (declaredTableDisjoint e.header rows)) false d s = .ok () at ok
      simp [validateElfFileWithSupport,a,t] at ok
      split at ok <;> contradiction
end RetagValidity
