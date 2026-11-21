import Patchelf.Elf.StoredNeeded
open Patchelf.Elf
namespace SearchCell
-- A counted interval includes the sentinel. The raw guard handles arbitrary requests with an early NUL.
def bytes (p b : ByteArray) (i : Nat) := p.extract i (i+b.size+1) = b.push 0 ∧
  (StringTable.findNullFrom b 0 0).getD b = b

theorem reads {p b i} : bytes p b i ↔ (StringTable.mk p).lookup i = some b := by
  constructor
  · rintro ⟨stored,plain⟩
    exact (StringTable.lookup_of_stored_bytes _ _ _ stored).trans (congrArg some plain)
  · intro seen
    obtain ⟨zero,chars⟩ := StringTable.lookup_window seen
    obtain ⟨bound,_⟩ := getElem?_eq_some_iff.mp zero
    change i+b.size < p.size at bound
    have stored : p.extract i (i+b.size+1) = b.push 0 := by
      rw [ByteArray.extract_eq_extract_append_extract (i+b.size) (by omega) (by omega), chars,
        ByteArray.extract_add_one (by omega), ByteArray.append_toByteArray_singleton]
      exact congrArg b.push (by simpa [bound] using zero)
    exact ⟨stored,Option.some.inj ((StringTable.lookup_of_stored_bytes _ _ _ stored).symm.trans seen)⟩

def decideRead (p : ByteArray) (i : Nat) (value : Option ByteArray) :
    Decidable ((StringTable.mk p).lookup i = value) :=
  match value with
  | none => inferInstance
  | some b =>
    letI : Decidable (bytes p b i) := by unfold bytes; infer_instance
    decidable_of_iff _ reads
end SearchCell
#print axioms SearchCell.reads
