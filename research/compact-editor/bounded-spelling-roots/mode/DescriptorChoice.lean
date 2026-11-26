import ElfTheory.Spelling

/-! The companion `descriptor-alias.py` follows the linked package's roots. At those
coordinates, this comparison asks for two new names and the original descriptor.
The original bounds determine which indices can hold the terminating NUL. Root
acquisition, file publication, directory changes, and other consumers belong to
the containing ELF interpretation. Run from theory with `lake env lean <this file>`. -/
namespace DescriptorChoice
open ElfTheory Coordinates Dependent Spelling

/-- Restrict the alternatives in the word/spelling bind to the offered indices.
    Each role may choose independently. Representability follows from the input type. -/
def among (word width pos len : Nat) (indices : List (Fin (256^width))) (name : ByteArray) :=
  indices.flatMap fun i => both [Word.requestAt word i.val width] ((atInverse pos len i.val).compile name)

theorem models_among :
    Models (among word width pos len indices name) file ↔
      (∃ i ∈ indices, Word.valueAt file word width = i.val) ∧ readAt word width pos len file = some name := by
  simp only [among,models_flatMap,models_both,(atInverse ..).exact_iff]
  simp only [Models,List.mem_singleton,exists_eq_left,
    Word.requestAt_iff _ _ _ _ (Fin.isLt _),readAt]
  constructor
  · rintro ⟨i,hi,h,r⟩; exact ⟨⟨i,hi,h⟩,by simpa only [h] using r⟩
  · rintro ⟨⟨i,hi,h⟩,r⟩; exact ⟨i,hi,h,by simpa only [h] using r⟩

/-- Pruning the existing dependent inverse before combining two readers preserves its
    models exactly on the offered indices. -/
theorem agrees_with_bind :
    Models (among word width pos len indices name) file ↔
      (∃ i ∈ indices, Word.valueAt file word width = i.val) ∧
      Models ((inverseAt word width pos len).compile name) file := by
  rw [models_among,(inverseAt ..).exact_iff]

def retain (old : Nat → UInt8) (pos len : Nat) : Alternatives Nat UInt8 :=
  [(List.range' pos len).map fun i => (.inl i,old i)]

theorem models_retain : Models (retain old pos len) file ↔
    ∀ i ∈ List.range' pos len, file i = old i := by
  simp only [retain,Models,List.mem_singleton,exists_eq_left,Satisfies,List.forall_mem_map,Probe.read,Sum.elim_inl]

-- Actual ELF64 file coordinates. DT_NEEDED and vn_file originally denote 324.
-- The projected original supplies the two operands, owner and descriptor; other bytes are irrelevant here.
private def original (i : Nat) : UInt8 :=
  if i = 65128 || i = 1060 then 68 else if i = 65129 || i = 1061 then 1
  else if 70396 ≤ i then "Other\x00\x00\x00NopeX\x00".toUTF8[i-70396]?.getD 0 else 0

private def pair (descSize : Nat) (xs : List (Fin (256^8))) (ys : List (Fin (256^4))) (name : ByteArray) :=
  both (among 65128 8 70080 332 xs name) <|
    both (among 1060 4 70080 332 ys name) (retain original 70404 descSize)

theorem failure_iff :
    Dependent.solve? (pair n xs ys name) original = none ↔ ¬ ∃ f,
      ((∃ i ∈ xs, Word.valueAt f 65128 8 = i.val) ∧ readAt 65128 8 70080 332 f = some name) ∧
      ((∃ i ∈ ys, Word.valueAt f 1060 4 = i.val) ∧ readAt 1060 4 70080 332 f = some name) ∧
      ∀ i ∈ List.range' 70404 n, f i = original i := by
  simp only [Dependent.solve?_eq_none_iff,pair,models_both,models_among,models_retain]

private def indices (descSize : Nat) (xs : List (Fin (256^8))) (ys : List (Fin (256^4))) (name : String) :=
  (Dependent.solve? (pair descSize xs ys name.toUTF8) original).map fun f =>
    (Word.valueAt f 65128 8,Word.valueAt f 1060 4)

set_option maxRecDepth 10000

-- The four-byte descriptor permits the common prefix to change just beyond it.
example : indices 4 [324,328,332] [324,328,332] "NopeY" = some (324,324) := by decide +kernel
-- The NUL of Nop would damage its last byte. Both operands move within the old pool.
example : indices 4 [324,328,332] [324,328,332] "Nop" = some (328,328) := by decide +kernel
-- The longer descriptor protects the new location too. 332 is outside the old extent.
example : indices 6 [324,328,332] [324,328,332] "Nop" = none := by decide +kernel
-- Offer a different in-bounds location to each role. The descriptor alone allows both.
example : indices 6 [320] [316] "Nop" = some (320,316) := by decide +kernel

-- Those two disjoint spellings occupy the original foreign owner. Enrolling it excludes both.
example : (Dependent.solve? (both (pair 6 [320] [316] "Nop".toUTF8)
    (retain original 70396 6)) original).isNone = true := by decide +kernel

end DescriptorChoice
