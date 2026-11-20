import RelocationParts

/- ELF64 REL/RELA: gABI, Relocation, Elf64_Rel/Elf64_Rela and ELF64_R_INFO.
https://gabi.xinuos.com/elf/06-reloc.html
The raw symbol-index component is not a claim that every psABI relocation uses
a symbol. Site retains the raw r_offset word; its address/section-offset meaning
depends on the ELF object type. REL's implicit memory addend is not in this row. -/
namespace ElfDenotation.TypedRelocations
open ScalarDescriptionProbe SharedDefinitionProbe
open Replacement.SymbolRelocations

inductive Kind where | rel | rela deriving Repr, DecidableEq

def width : Kind → Nat | .rel => 16 | .rela => 24
def Addend : Kind → Type | .rel => PUnit | .rela => Int64

instance (kind : Kind) : DecidableEq (Addend kind) := by
  cases kind <;> dsimp [Addend] <;> infer_instance

structure Row (kind : Kind) where
  site : UInt64
  rawSymbol : UInt32
  typeCode : UInt32
  addend : Addend kind
  deriving DecidableEq

def signed64 : UInt64 ≃ Int64 where
  toFun := fun bits => Int64.ofBitVec bits.toBitVec
  invFun := fun value => UInt64.ofBitVec value.toBitVec
  left_inv bits := by simp
  right_inv value := by simp

theorem signed64_meaning (bits : UInt64) : (signed64 bits).toInt = bits.toBitVec.toInt :=
  Int64.toInt_ofBitVec _

private def fields (kind : Kind) :
    (UInt64 × ((UInt32 × UInt32) × Addend kind)) ≃ Row kind where
  toFun value := ⟨value.1,value.2.1.1,value.2.1.2,value.2.2⟩
  invFun row := (row.site,((row.rawSymbol,row.typeCode),row.addend))
  left_inv value := by rcases value with ⟨site,⟨⟨symbol,type⟩,addend⟩⟩; rfl
  right_inv row := by cases row; rfl

/-- Both directions are one composed interpretation, with the byte order as
the only scalar parameter. The encoder is this equivalence's inverse. -/
def rowEquiv (order : ByteOrder) : (kind : Kind) → Bytes (width kind) ≃ Row kind
  | .rel =>
    (Description.pair (.opaque 8) (.opaque 8)).interpret |>.trans <|
      (Equiv.prodCongr (uint64 order) ((uint64 order).trans relocationParts)).trans <|
      (Equiv.prodCongr (Equiv.refl UInt64) (Equiv.prodPUnit (UInt32 × UInt32)).symm).trans <|
      fields .rel
  | .rela =>
    (Description.pair (.opaque 8) (.pair (.opaque 8) (.opaque 8))).interpret |>.trans <|
      (Equiv.prodCongr (uint64 order)
        (Equiv.prodCongr ((uint64 order).trans relocationParts) ((uint64 order).trans signed64))).trans <|
      fields .rela

theorem bytes_roundtrip (order : ByteOrder) (kind : Kind) (bytes : Bytes (width kind)) :
    (rowEquiv order kind).symm (rowEquiv order kind bytes) = bytes :=
  (rowEquiv order kind).symm_apply_apply bytes

theorem row_roundtrip (order : ByteOrder) (kind : Kind) (row : Row kind) :
    rowEquiv order kind ((rowEquiv order kind).symm row) = row :=
  (rowEquiv order kind).apply_symm_apply row

def decode (order : ByteOrder) (kind : Kind) (bytes : ByteArray) : Option (Row kind) :=
  if fits : bytes.size = width kind then
    some (rowEquiv order kind (fun i => bytes[i.val]'(by rw [fits]; exact i.isLt)))
  else none

def encode (order : ByteOrder) (kind : Kind) (row : Row kind) : ByteArray :=
  toByteArray ((rowEquiv order kind).symm row)

theorem decode_complete (success : decode order kind bytes = some row) : bytes.size = width kind := by
  unfold decode at success
  split at success
  · assumption
  · cases success

theorem no_truncated_row (short : bytes.size < width kind) : decode order kind bytes = none := by
  simp [decode,show bytes.size ≠ width kind by omega]

theorem encode_size (order : ByteOrder) (kind : Kind) (row : Row kind) :
    (encode order kind row).size = width kind := toByteArray_size _

theorem decode_encode (order : ByteOrder) (kind : Kind) (row : Row kind) :
    decode order kind (encode order kind row) = some row := by
  unfold decode
  rw [dite_eq_left (encode_size order kind row)]
  have wire : (fun i : Fin (width kind) =>
      (encode order kind row)[i.val]'(by rw [encode_size]; exact i.isLt)) =
      (rowEquiv order kind).symm row := by
    funext i
    exact toByteArray_get _ i
  rw [wire,row_roundtrip]

theorem encode_decode (success : decode order kind bytes = some row) :
    encode order kind row = bytes := by
  have fits := decode_complete success
  unfold decode at success
  rw [dite_eq_left fits] at success
  have same := Option.some.inj success
  rw [← same]
  unfold encode
  rw [(rowEquiv order kind).symm_apply_apply]
  apply ByteArray.ext
  apply Array.ext
  · change bytes.data.size = width kind at fits
    simpa only [toByteArray,Array.size_ofFn] using fits.symm
  · intro index leftBound rightBound
    simp only [toByteArray,Array.getElem_ofFn]
    rfl

theorem decode_iff (order : ByteOrder) (kind : Kind) (bytes : ByteArray) (row : Row kind) :
    decode order kind bytes = some row ↔ encode order kind row = bytes := by
  constructor
  · exact encode_decode
  · intro same
    rw [← same,decode_encode]

#print axioms rowEquiv
#print axioms bytes_roundtrip
#print axioms decode_encode
#print axioms encode_decode
end ElfDenotation.TypedRelocations
