import TypedRows
import SymbolRows
import Mathlib.Data.List.OfFn

/- A complete contiguous ELF64 REL/RELA table. The fixed-count interpretation
is a product of the SAME row equivalence, with the shared contiguous row view.
The public list carries complete typed rows; its length is the row count.
No word array, duplicate count field or independently authored scalar codec. -/
namespace ElfDenotation.TypedRelocations
namespace Table
open ScalarDescriptionProbe

theorem width_positive (kind : Kind) : 0 < width kind := by cases kind <;> decide

def tableEquiv (order : ByteOrder) (kind : Kind) (count : Nat) :
    Bytes (count*width kind) ≃ (Fin count → Row kind) :=
  (Symbols.rowsEquiv count (width kind)).trans (Equiv.piCongrRight fun _ => rowEquiv order kind)

theorem bytes_roundtrip (order : ByteOrder) (kind : Kind) (count : Nat)
    (bytes : Bytes (count*width kind)) :
    (tableEquiv order kind count).symm (tableEquiv order kind count bytes) = bytes :=
  (tableEquiv order kind count).symm_apply_apply bytes

theorem rows_roundtrip (order : ByteOrder) (kind : Kind) (count : Nat)
    (rows : Fin count → Row kind) :
    tableEquiv order kind count ((tableEquiv order kind count).symm rows) = rows :=
  (tableEquiv order kind count).apply_symm_apply rows

theorem row_at (order : ByteOrder) (kind : Kind) (count : Nat)
    (bytes : Bytes (count*width kind)) (row : Fin count) :
    tableEquiv order kind count bytes row = rowEquiv order kind (fun column =>
      bytes ⟨column.val+width kind*row.val,by
        have := row.isLt; have := column.isLt
        cases kind <;> simp [width] at * <;> omega⟩) := by rfl

def decode (order : ByteOrder) (kind : Kind) (bytes : ByteArray) : Option (List (Row kind)) :=
  if complete : bytes.size % width kind = 0 then
    let count := bytes.size / width kind
    have size : count*width kind = bytes.size := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero complete)
    some (List.ofFn (tableEquiv order kind count
      (fun i => bytes[i.val]'(by rw [← size]; exact i.isLt))))
  else none

private def emitTuple (order : ByteOrder) (kind : Kind)
    (table : Σ count, Fin count → Row kind) : ByteArray :=
  toByteArray ((tableEquiv order kind table.1).symm table.2)

def encode (order : ByteOrder) (kind : Kind) (rows : List (Row kind)) : ByteArray :=
  emitTuple order kind (List.equivSigmaTuple rows)

theorem encode_size (order : ByteOrder) (kind : Kind) (rows : List (Row kind)) :
    (encode order kind rows).size = rows.length*width kind := toByteArray_size _

theorem decode_at_size (size : bytes.size = count*width kind) :
    decode order kind bytes = some (List.ofFn (tableEquiv order kind count
      (fun i => bytes[i.val]'(by rw [size]; exact i.isLt)))) := by
  have complete : bytes.size % width kind = 0 := by rw [size]; simp
  have quotient : bytes.size / width kind = count := by
    rw [size,Nat.mul_div_cancel _ (width_positive kind)]
  subst count
  simp only [decode,dite_eq_left complete]

theorem decode_complete (success : decode order kind bytes = some rows) :
    bytes.size = rows.length*width kind := by
  unfold decode at success
  split at success
  next complete =>
    have same := Option.some.inj success
    rw [← same,List.length_ofFn]
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero complete)).symm
  next incomplete => cases success

theorem decode_count (success : decode order kind bytes = some rows) :
    rows.length = bytes.size / width kind := by
  rw [decode_complete success,Nat.mul_div_cancel _ (width_positive kind)]

theorem no_partial_row (incomplete : bytes.size % width kind ≠ 0) : decode order kind bytes = none := by
  simp [decode,incomplete]

theorem decode_encode (order : ByteOrder) (kind : Kind) (rows : List (Row kind)) :
    decode order kind (encode order kind rows) = some rows := by
  rw [decode_at_size (encode_size order kind rows)]
  have wire : (fun i : Fin (rows.length*width kind) =>
      (encode order kind rows)[i.val]'(by rw [encode_size]; exact i.isLt)) =
      (tableEquiv order kind rows.length).symm (fun i => rows[i.val]) := by
    funext i
    exact toByteArray_get _ i
  rw [wire,rows_roundtrip,List.ofFn_getElem]

private theorem bytes_of_view (bytes : ByteArray) (n : Nat) (size : bytes.size = n) :
    toByteArray (fun i : Fin n => bytes[i.val]'(by rw [size]; exact i.isLt)) = bytes := by
  subst n
  exact byteArray_roundtrip bytes

theorem encode_decode (success : decode order kind bytes = some rows) :
    encode order kind rows = bytes := by
  have size := decode_complete success
  rw [decode_at_size size] at success
  have same := Option.some.inj success
  let tuple : Σ count, Fin count → Row kind :=
    ⟨rows.length,tableEquiv order kind rows.length (fun i => bytes[i.val]'(by rw [size]; exact i.isLt))⟩
  change List.equivSigmaTuple.symm tuple = rows at same
  rw [← same]
  unfold encode
  rw [Equiv.apply_symm_apply]
  change toByteArray ((tableEquiv order kind rows.length).symm
    (tableEquiv order kind rows.length (fun i => bytes[i.val]'(by rw [size]; exact i.isLt)))) = bytes
  rw [(tableEquiv order kind rows.length).symm_apply_apply]
  exact bytes_of_view bytes _ size

theorem decode_iff (order : ByteOrder) (kind : Kind) (bytes : ByteArray) (rows : List (Row kind)) :
    decode order kind bytes = some rows ↔ encode order kind rows = bytes := by
  constructor
  · exact encode_decode
  · intro same
    rw [← same,decode_encode]

theorem admits_iff (order : ByteOrder) (kind : Kind) (bytes : ByteArray) :
    (∃ rows, decode order kind bytes = some rows) ↔ bytes.size % width kind = 0 := by
  constructor
  · rintro ⟨rows,observed⟩
    rw [decode_complete observed]
    simp
  · intro complete
    simp only [decode,dite_eq_left complete]
    exact ⟨_,rfl⟩

-- Repeated sites retain both rows in order; the grammar does not execute or
-- classify them, drop records, or interpret a table as a set of writes.
#print axioms tableEquiv
#print axioms decode_encode
#print axioms encode_decode
#print axioms row_at
#print axioms admits_iff
#print axioms decode_complete
end Table
end ElfDenotation.TypedRelocations
