import Patchelf.Main

/-- The two projections used in the legacy parser preserve every possible byte
    sequence, including malformed UTF-8. This states the value law of the
    representation, independently of a particular set of command options. -/
theorem legacy_byte_projection (b : ByteArray) :
    ByteArray.mk ((String.ofList (b.data.toList.map fun v => Char.ofNat v.toNat)).toList.toArray.map
      fun c => c.toNat.toUInt8) = b := by
  have one (v : UInt8) : (Char.ofNat v.toNat).toNat.toUInt8 = v := by
    have small := v.toNat_lt
    have valid : v.toNat.isValidChar := Or.inl (by omega)
    simp [Char.ofNat,valid,Char.toNat,Char.ofNatAux]
  cases b with
  | mk a => simp [Function.comp_def, one]

#print axioms legacy_byte_projection
