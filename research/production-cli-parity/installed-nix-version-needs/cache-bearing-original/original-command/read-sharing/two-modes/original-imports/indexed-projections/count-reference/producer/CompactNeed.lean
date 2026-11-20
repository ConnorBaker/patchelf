import Patchelf.Elf.ResolutionCache
import Patchelf.Elf.ByteLevel
open Patchelf.Elf Reader Writer Encoder
namespace Patchelf.Elf.ResolutionCache
/-- Source sh_info must be coherent as an optional section index and remain the same count. -/
def CountCoherent (e : ElfFile) (row : ByteArray) (note : Nat) : Prop :=
  let info := readU32 row 44
  let flagged := readU64 row 8 &&& 0x40 != 0
  (flagged && info != 0 && (info.toNat == note || info.toNat ≥ e.sections.size)) = false ∧
    (!flagged || info.toNat ≤ note) = true

private theorem adjusted_rank (i : UInt32) (note : Nat) (other : i.toNat ≠ note) :
    (if i.toNat == note then 0 else if i.toNat > note then i-1 else i).toNat =
      if i.toNat < note then i.toNat else i.toNat-1 := by
  simp only [show (i.toNat == note) = false from by simp [other],Bool.false_eq_true,↓reduceIte]
  by_cases above : note < i.toNat
  · have one : (1 : UInt32) ≤ i := UInt32.le_iff_toNat_le.mpr (by change 1 ≤ i.toNat; omega)
    rw [if_pos above,UInt32.toNat_sub_of_le _ _ one]
    simp only [show ¬i.toNat < note by omega,↓reduceIte]
    rfl
  · rw [if_neg above,if_pos (by omega : i.toNat < note)]

/-- Actual compactRow, not a second writer: count preservation and ranked numeric pool link. -/
theorem compactRow_verneed (e : ElfFile) (src row : ByteArray) (note start : Nat)
    (room : 48 ≤ row.size) (kind : readU32 row 4 = 0x6ffffffe)
    (coherent : CountCoherent e row note) (other : (readU32 row 40).toNat ≠ note) :
    ∃ b, compactRow e src row note start = .ok (true,b) ∧ b.size = row.size ∧
      readU32 b 44 = readU32 row 44 ∧
      (readU32 b 40).toNat =
        (if (readU32 row 40).toNat < note then (readU32 row 40).toNat else (readU32 row 40).toNat-1) := by
  let adjust := fun (i : UInt32) => if i.toNat == note then 0 else if i.toNat > note then i-1 else i
  let b := splice row 40 (writeU32 (adjust (readU32 row 40)))
  obtain ⟨safe,kept⟩ := coherent
  refine ⟨b,?_,splice_size _ _ _,?_,?_⟩
  · simp only [compactRow,kind,safe,kept,Bool.false_eq_true,↓reduceIte]
    rfl
  · exact readU32_splice_disjoint row 40 _ (by simp; omega) 44 (by omega) (by simp)
  · rw [readU32_splice_at_off_inside row 40 _ (by simp; omega) 40 (by omega) (by simp),Nat.sub_self,readU32_writeU32]
    exact adjusted_rank _ _ other
end Patchelf.Elf.ResolutionCache
#print axioms Patchelf.Elf.ResolutionCache.compactRow_verneed
namespace Patchelf.Elf.ResolutionCache
/-- On a genuine removed ordinal, coherence is just the direct original count law. -/
theorem countCoherent_iff (e : ElfFile) (row : ByteArray) (note : Nat)
    (positive : 0 < note) (removed : note < e.sections.size) :
    CountCoherent e row note ↔
      (readU64 row 8 &&& 0x40 = 0 ∨ (readU32 row 44).toNat < note) := by
  by_cases flag : readU64 row 8 &&& 0x40 = 0
  · simp [CountCoherent,flag]
  · by_cases small : (readU32 row 44).toNat < note
    · have ne : (readU32 row 44).toNat ≠ note := by omega
      have bound : ¬(readU32 row 44).toNat ≥ e.sections.size := by omega
      simp [CountCoherent,flag,small,ne,bound,Nat.le_of_lt small]
    · by_cases eq : (readU32 row 44).toNat = note
      · have nonzero : readU32 row 44 ≠ 0 := by intro h; simp [h] at eq; omega
        simp [CountCoherent,flag,eq,nonzero]
      · have above : ¬(readU32 row 44).toNat ≤ note := by omega
        simp [CountCoherent,flag,small,above]

/-- The ranked link still selects the same original section occurrence. -/
theorem compactRow_verneed_referent (e : ElfFile) (src row : ByteArray) (note start : Nat)
    (room : 48 ≤ row.size) (kind : readU32 row 4 = 0x6ffffffe)
    (positive : 0 < note) (removed : note < e.sections.size)
    (count : readU64 row 8 &&& 0x40 = 0 ∨ (readU32 row 44).toNat < note)
    (other : (readU32 row 40).toNat ≠ note) :
    ∃ b, compactRow e src row note start = .ok (true,b) ∧ readU32 b 44 = readU32 row 44 ∧
      (e.sections.eraseIdx note removed)[(readU32 b 40).toNat]? = e.sections[(readU32 row 40).toNat]? := by
  obtain ⟨b,computed,_,same,rank⟩ := compactRow_verneed e src row note start room kind
    ((countCoherent_iff e row note positive removed).mpr count) other
  refine ⟨b,computed,same,?_⟩
  rw [rank]
  by_cases before : (readU32 row 40).toNat < note
  · simpa only [if_pos before] using Array.getElem?_eraseIdx_of_lt (xs:=e.sections) removed before
  · have ge : note ≤ (readU32 row 40).toNat-1 := by omega
    simpa only [if_neg before,Nat.sub_add_cancel (by omega : 1 ≤ (readU32 row 40).toNat)] using
      Array.getElem?_eraseIdx_of_ge (xs:=e.sections) removed ge
end Patchelf.Elf.ResolutionCache
#print axioms Patchelf.Elf.ResolutionCache.compactRow_verneed_referent
