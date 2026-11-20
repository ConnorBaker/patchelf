import Patchelf.Elf.ClassPlacement
import Patchelf.Elf.InterpSection
namespace Patchelf.Elf.CountedPath
open StringTable

/-- Equality of the selected counted slice supplies its own bounds. -/
theorem lookup_stored (pool raw : ByteArray) (at_ : Nat)
    (stored : pool.extract at_ (at_ + raw.size + 1) = raw.push 0) :
    (StringTable.mk pool).lookup at_ = some (InterpSection.visible raw) := by
  have size := congrArg ByteArray.size stored
  simp only [ByteArray.size_extract,ByteArray.size_push] at size
  have room : at_ + raw.size < pool.size := by omega
  have pushed : raw.push 0 = raw ++ ⟨#[0]⟩ := by apply ByteArray.ext; rw [ByteArray.data_append]; rfl
  have initial (i : Nat) (hi : i ≤ raw.size) :
      pool.extract at_ (at_+i) = raw.extract 0 i := by
    have h := congrArg (fun (x : ByteArray) => x.extract 0 i) stored
    simpa [ByteArray.extract_extract, Nat.min_eq_left (by omega : at_+i ≤ at_+raw.size+1),
      pushed,ByteArray.extract_append,Nat.sub_eq_zero_of_le hi] using h
  have byteAt (i : Nat) (hi : i ≤ raw.size) :
      pool[at_+i]'(by omega) = (raw.push 0)[i]'(by simp; omega) := by
    have valid : i < (pool.extract at_ (at_+raw.size+1)).size := by rw [stored]; simp; omega
    rw [← ByteArray.getElem_extract valid]
    congr 1
  let rec scan (i : Nat) (hi : i ≤ raw.size) :
      findNullFrom pool at_ (at_+i) =
        some ((findNullFrom raw 0 i).getD raw) := by
    rw [findNullFrom.eq_def pool,findNullFrom.eq_def raw,dif_pos (by omega)]
    by_cases h : i < raw.size
    · rw [dif_pos h,byteAt i hi,show (raw.push 0)[i]'(by simp; omega) = raw[i] from Array.getElem_push_lt h]
      split
      · simp [initial i hi]
      · simpa [Nat.add_assoc] using scan (i+1) (by omega)
    · have e : i = raw.size := by omega
      subst i
      have endByte : (raw.push 0)[raw.size] = 0 := Array.getElem_push_eq
      simp [h,byteAt _ hi,initial _ hi,endByte]
  termination_by raw.size - i
  simpa [StringTable.lookup,show ¬ at_ ≥ pool.size by omega,InterpSection.visible] using scan 0 (by omega)

/-- The existing path setter and the separate linked table reader agree at this selected origin. -/
theorem requested_lookup (pool raw : ByteArray) (off : Nat)
    (stored : pool.extract off (off + raw.size + 1) = raw.push 0) :
    ClassView.requestedCString pool off raw = .ok (InterpSection.visible raw) ∧
    (StringTable.mk pool).lookup off = some (InterpSection.visible raw) := by
  refine ⟨?_, lookup_stored _ _ _ stored⟩
  have self : (raw.push 0 == raw.push 0) = true := by change ((raw.data.push 0) == (raw.data.push 0)) = true; simp
  unfold ClassView.requestedCString InterpSection.visible
  cases StringTable.findNullFrom raw 0 0 <;>
    simp [stored,self,ClassView.need,bind,Except.bind,pure,Except.pure]

end Patchelf.Elf.CountedPath
